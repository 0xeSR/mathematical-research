import ReverseEntropyGeometry
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Real Set MeasureTheory
open scoped BigOperators

noncomputable section
namespace ReverseEntropy

structure ShannonDensity where
  density : ℝ → ℝ
  nonnegative : ∀ x, 0 ≤ density x
  integrable : Integrable density
  mass_one : ∫ x, density x = 1
  integrable_entropy : Integrable (fun x => negMulLog (density x))

def h (f : ShannonDensity) : ℝ := ∫ x, negMulLog (f.density x)
def mixes (p : Fin 3 → ℝ) (f : Fin 3 → ShannonDensity) (g : ShannonDensity) : Prop :=
  ∀ x, g.density x = ∑ j, p j * (f j).density x

/-- The density after multiplying a one-dimensional variable by a positive scalar. -/
def scale (f : ShannonDensity) (c : ℝ) (hc : 0 < c) : ShannonDensity where
  density x := c⁻¹ * f.density (c⁻¹*x)
  nonnegative x := mul_nonneg (inv_nonneg.mpr hc.le) (f.nonnegative _)
  integrable := (f.integrable.comp_mul_left' (inv_ne_zero hc.ne')).const_mul _
  mass_one := by
    rw [integral_const_mul, Measure.integral_comp_inv_mul_left, f.mass_one, abs_of_pos hc]
    simp [hc.ne']
  integrable_entropy := by
    simp only [Real.negMulLog_mul]
    exact ((f.integrable.comp_mul_left' (inv_ne_zero hc.ne')).mul_const _).add
      ((f.integrable_entropy.comp_mul_left' (inv_ne_zero hc.ne')).const_mul _)

theorem h_scale (f : ShannonDensity) (c : ℝ) (hc : 0 < c) :
    h (scale f c hc) = h f + log c := by
  unfold h
  change (∫ x, negMulLog (c⁻¹ * f.density (c⁻¹*x))) = _
  have hi := f.integrable.comp_mul_left' (inv_ne_zero hc.ne')
  have hj := f.integrable_entropy.comp_mul_left' (inv_ne_zero hc.ne')
  simp only [negMulLog_mul]
  rw [integral_add (hi.mul_const _) (hj.const_mul _), integral_mul_const,
    integral_const_mul, Measure.integral_comp_inv_mul_left f.density,
    Measure.integral_comp_inv_mul_left (fun x => negMulLog (f.density x)),
    f.mass_one, abs_of_pos hc]
  simp only [smul_eq_mul, mul_one, negMulLog, log_inv]
  field_simp
  ring

private theorem negMulLog_sum_le (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    negMulLog (∑ i, a i) ≤ ∑ i, negMulLog (a i) := by
  unfold Real.negMulLog
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : a i = 0
  · simp [hi]
  have hp : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
  have hs : a i ≤ ∑ i, a i :=
    Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_univ i)
  have hl := Real.log_le_log hp hs
  linarith [mul_le_mul_of_nonneg_left hl (ha i)]

private theorem weight_entropy (p : Fin 3 → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) :
    (∑ j, negMulLog (p j)) ≤ log 3 := by
  have hj := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ) (w := fun _ : Fin 3 => (1/3 : ℝ)) (p := p)
    (fun _ _ => by norm_num) (by norm_num)
    (fun j _ => hp j)
  simp only [smul_eq_mul, ← Finset.mul_sum, hs, mul_one] at hj
  have he : negMulLog (1/3 : ℝ) = (1/3 : ℝ) * log 3 := by
    rw [show (1/3:ℝ) = (3:ℝ)⁻¹ by norm_num]
    simp [negMulLog, Real.log_inv]
  rw [he] at hj
  linarith only [hj]

/-- Both Shannon mixture inequalities for three absolutely continuous components. -/
theorem mixture_bounds {p : Fin 3 → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    {f : Fin 3 → ShannonDensity} {g : ShannonDensity} (hm : mixes p f g) :
    (∑ j, p j * h (f j)) ≤ h g ∧ h g ≤ (∑ j, p j * h (f j)) + log 3 := by
  have hI (j : Fin 3) : Integrable (fun x => p j * negMulLog ((f j).density x)) :=
    (f j).integrable_entropy.const_mul _
  have hJ (j : Fin 3) : Integrable (fun x => (f j).density x * negMulLog (p j)) :=
    (f j).integrable.mul_const _
  have hsum :
      (∫ x, ∑ j, p j * negMulLog ((f j).density x)) = ∑ j, p j * h (f j) := by
    rw [integral_finsetSum _ (fun j _ => hI j)]
    simp [h, integral_const_mul]
  constructor
  · rw [← hsum]
    apply integral_mono (integrable_finsetSum _ (fun j _ => hI j)) g.integrable_entropy
    intro x
    dsimp only
    rw [hm x]
    simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum
      (t := Finset.univ) (w := p) (p := fun j => (f j).density x)
      (fun j _ => hp j) hs (fun j _ => (f j).nonnegative x)
  · have hupper : h g ≤ ∫ x, ∑ j,
        (negMulLog (p j * (f j).density x)) := by
      apply integral_mono g.integrable_entropy
      · apply integrable_finsetSum
        intro j _
        simp only [negMulLog_mul]
        exact (hJ j).add (hI j)
      · intro x
        dsimp only
        rw [hm x]
        exact negMulLog_sum_le _ (fun j => mul_nonneg (hp j) ((f j).nonnegative x))
    have hi :
        (∫ x, ∑ j, negMulLog (p j * (f j).density x)) =
          (∑ j, p j * h (f j)) + ∑ j, negMulLog (p j) := by
      simp only [negMulLog_mul, Finset.sum_add_distrib]
      rw [integral_add (integrable_finsetSum _ (fun j _ => hJ j))
          (integrable_finsetSum _ (fun j _ => hI j)), hsum,
        integral_finsetSum _ (fun j _ => hJ j)]
      simp [integral_mul_const, ShannonDensity.mass_one, add_comm]
    rw [hi] at hupper
    exact hupper.trans (add_le_add_right (weight_entropy p hp hs) _)

/-- The entropy comparison step uses the explicit regime comparisons as
hypotheses and the actual Shannon mixture inequalities. -/
theorem ratio_from_regime_comparisons {L : ℝ} (hL : 1024 ≤ L)
    {p : Fin 3 → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (hInner : (1/3:ℝ) < p 0) (hOuter : (1/3:ℝ) < p 2)
    {X Y D : ShannonDensity} {x y d : Fin 3 → ShannonDensity}
    (hX : mixes p x X) (hY : mixes p y Y) (hD : mixes p d D)
    (hx : ∀ j, h (x j) ≤ h (d j)) (hy : ∀ j, h (y j) ≤ h (d j))
    (hxO : log (L/2) ≤ h (d 2) - h (x 2))
    (hyI : log L ≤ h (d 0) - h (y 0)) :
    (L/2) ^ (1/3 : ℝ) / 6 < exp (h D) / (exp (h X) + exp (h Y)) := by
  have hpos : 0 < L/2 := by linarith
  have hl : 0 < log (L/2) := Real.log_pos (by linarith)
  have hl' : log (L/2) ≤ log L := Real.log_le_log hpos (by linarith)
  have hsum (q : Fin 3 → ShannonDensity) (Q : ShannonDensity) (hm : mixes p q Q)
      (hq : ∀ j, h (q j) ≤ h (d j)) (i : Fin 3) (hi : log (L/2) ≤ h (d i) - h (q i))
      (hval : 1/3 < p i) :
      h Q + (log (L/2)/3 - log 3) < h D := by
    have hle := (mixture_bounds hp hs hm).2
    have hge := (mixture_bounds hp hs hD).1
    have hm' := mul_le_mul_of_nonneg_left hi (hp i)
    have hlt := mul_lt_mul_of_pos_right hval hl
    have hterm : p i * (h (d i) - h (q i)) ≤
        ∑ j, p j * (h (d j) - h (q j)) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hp j) (sub_nonneg.mpr (hq j)))
        (Finset.mem_univ i)
    simp only [mul_sub, Finset.sum_sub_distrib] at hterm
    linarith
  have hx' := Real.exp_lt_exp.mpr (hsum x X hX hx 2 hxO hOuter)
  have hy' := Real.exp_lt_exp.mpr (hsum y Y hY hy 0 (hl'.trans hyI) hInner)
  have hc : exp (log (L/2)/3 - log 3) = (L/2) ^ (1/3 : ℝ) / 3 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 3), Real.rpow_def_of_pos hpos]
    congr 2
    ring
  rw [Real.exp_add, hc] at hx' hy'
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [hx',hy',show (L/2) ^ (1/3 : ℝ) / 6 * (exp (h X) + exp (h Y)) =
    (exp (h X) * ((L/2)^ (1/3 : ℝ)/3) + exp (h Y) * ((L/2)^ (1/3 : ℝ)/3))/2 by ring]

theorem bound_at_1024 : ((1024 : ℝ)/2) ^ (1/3 : ℝ) / 6 = 4/3 := by
  rw [show (1024:ℝ)/2 = (8:ℝ) ^ (3:ℝ) by norm_num [Real.rpow_ofNat],
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8)]
  norm_num

theorem unbounded_quantitative_bound (M : ℝ) (hM : 0 < M) :
    ∃ L : ℝ, 1024 ≤ L ∧ M ≤ (L/2) ^ (1/3 : ℝ)/6 := by
  let L := max (1024:ℝ) (2 * (6*M) ^ (3:ℝ))
  refine ⟨L, le_max_left _ _, ?_⟩
  have hb : (6*M) ^ (3:ℝ) ≤ L/2 := by
    have hle : 2 * (6*M) ^ (3:ℝ) ≤ L := le_max_right _ _
    linarith
  have hq := Real.rpow_le_rpow (show 0 ≤ (6*M)^(3:ℝ) by positivity) hb
    (by norm_num : (0:ℝ) ≤ 1/3)
  rw [← Real.rpow_mul (by positivity : 0 ≤ 6*M), show (3:ℝ)*(1/3)=1 by ring, Real.rpow_one] at hq
  linarith

end ReverseEntropy

import ReverseEntropyGeometry

open Real Set MeasureTheory
open scoped Interval

noncomputable section
namespace ReverseEntropy

def scaleWeight (L t : ℝ) : ℝ := width L t * t ^ (-beta L)
def innerMass (L : ℝ) : ℝ := ∫ t in 1..S, scaleWeight L t
def transitionMass (L : ℝ) : ℝ := ∫ t in S..R L, scaleWeight L t
def outerMass (L : ℝ) : ℝ := ∫ t in R L..T L, scaleWeight L t
def totalMass (L : ℝ) : ℝ := ∫ t in 1..T L, scaleWeight L t

private theorem powerIntegral {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hq : 0 < q) :
    (∫ t in a..b, t ^ (-1-q)) = (a ^ (-q) - b ^ (-q))/q := by
  rw [integral_rpow]
  · rw [show -1-q+1 = -q by ring]
    ring
  · exact Or.inr ⟨by linarith, by rw [uIcc_of_le hab]; intro h; linarith [h.1]⟩

private theorem powerContinuous {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (q : ℝ) :
    ContinuousOn (fun t : ℝ => t ^ q) [[a,b]] := by
  rw [uIcc_of_le hab]
  intro x hx
  exact (Real.continuousAt_rpow_const x q (Or.inl (ha.trans_le hx.1).ne')).continuousWithinAt

private theorem scaleContinuous {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (scaleWeight L) [[a,b]] := by
  apply ContinuousOn.mul _ (powerContinuous ha hab _)
  unfold width
  fun_prop

private theorem negPow_le_one {x q : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q) :
    x ^ (-q) ≤ 1 := by
  simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1) hx (neg_nonpos.mpr hq)

private theorem exponent_bound {L : ℝ} (hL : 1024 ≤ L) :
    delta L * log (R L) ≤ 1/4 := by
  have hLpos : 0 < L := by linarith
  have hLog : log (R L) = 2 * log L + 100 := by
    unfold R S
    rw [log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp]
    norm_num
  rw [hLog, delta]
  have hd : 0 < 100*L^2 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hd]
  nlinarith [Real.log_le_sub_one_of_pos hLpos, sq_nonneg (L-1024)]

theorem scale_orders {L : ℝ} (hL : 1024 ≤ L) : 1 ≤ S ∧ S ≤ R L ∧ R L ≤ T L := by
  have hp : 0 < L := by linarith
  have hd : 0 < delta L := by unfold delta; positivity
  have hs : S ≤ R L := by
    unfold R
    have hsq : 1 ≤ L^2 := by nlinarith
    simpa using mul_le_mul_of_nonneg_right hsq (show 0 ≤ S by unfold S; positivity)
  refine ⟨one_le_S, hs, ?_⟩
  unfold T
  simpa using mul_le_mul_of_nonneg_left
    (one_le_exp_iff.mpr (show 0 ≤ 4 / delta L by positivity)) (show 0 ≤ R L by linarith [one_le_S])

theorem inner_bounds {L : ℝ} (hL : 1024 ≤ L) :
    75*L ≤ innerMass L ∧ innerMass L ≤ 100*L := by
  have hp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hd : 0 < delta L := by unfold delta; positivity
  have hform : innerMass L = L * ((1 - exp (-(100*delta L)))/delta L) := by
    unfold innerMass
    calc
      _ = ∫ t in 1..S, L * t ^ (-1-delta L) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le one_le_S]
        intro t ht
        unfold scaleWeight
        rw [width_piecewise L t hL1, if_pos ht.2, mul_assoc]
        nth_rw 1 [← Real.rpow_one t]
        rw [
          ← Real.rpow_add (show 0 < t by linarith [ht.1])]
        rw [show (1:ℝ) + -beta L = -1-delta L by unfold beta; ring]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, powerIntegral zero_lt_one one_le_S hd, one_rpow,
          rpow_def_of_pos (show 0 < S by unfold S; positivity)]
        simp [S, mul_neg]
  have hx : 100*delta L ≤ 1/4 := by
    unfold delta
    have hden : 0 < 100 * L^2 := by positivity
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hden]
    nlinarith
  have he₁ := one_sub_le_exp_neg (100*delta L)
  have hlow : (3/4:ℝ)*(100*delta L) ≤ 1 - exp (-(100*delta L)) := by
    let x := 100*delta L
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hz : exp (-x) ≤ 1/(1+x) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])
    have hz' : 1-1/(1+x) = x/(1+x) := by field_simp; ring
    have hb : (3/4:ℝ)*x ≤ x/(1+x) := by
      apply (le_div_iff₀ (by linarith)).mpr
      have hx' : x ≤ 1/4 := hx
      nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx')]
    linarith
  rw [hform]
  constructor
  · have h := (le_div_iff₀ hd).mpr (show 75 * delta L ≤ 1 - exp (-(100*delta L)) by linarith)
    simpa [mul_comm] using mul_le_mul_of_nonneg_left h hp.le
  · have h := (div_le_iff₀ hd).mpr (show 1 - exp (-(100*delta L)) ≤ 100 * delta L by linarith)
    simpa [mul_comm] using mul_le_mul_of_nonneg_left h hp.le

private theorem tail_formula {L a b : ℝ} (hL : 1024 ≤ L) (ha : S ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, scaleWeight L t) =
      (1/L) * (∫ t in a..b, t ^ (-1-delta L)) +
      ((L^2-1)*S/L) * (∫ t in a..b, t ^ (-1-(1+delta L))) := by
  have hp : 0 < L := by linarith
  have ha' : 0 < a := by linarith [one_le_S]
  let f := fun t : ℝ => (1/L) * t ^ (-1-delta L)
  let g := fun t : ℝ => ((L^2-1)*S/L) * t ^ (-1-(1+delta L))
  have hf : IntervalIntegrable f volume a b :=
    ((powerContinuous ha' hab _).const_mul _).intervalIntegrable
  have hg : IntervalIntegrable g volume a b :=
    ((powerContinuous ha' hab _).const_mul _).intervalIntegrable
  calc
    _ = ∫ t in a..b, f t + g t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro t ht
      have ht0 : 0 < t := ha'.trans_le ht.1
      dsimp only [scaleWeight, f, g]
      rw [width_of_ge L t (by linarith) (ha.trans ht.1),
        show (-1-(1+delta L)) = -beta L by unfold beta; ring,
        show (-1-delta L) = 1 + -beta L by unfold beta; ring,
        rpow_add ht0, rpow_one]
      ring
    _ = _ := by rw [intervalIntegral.integral_add hf hg]; simp [f,g,intervalIntegral.integral_const_mul]

private theorem fast_bound {L a b : ℝ} (hL : 1024 ≤ L) (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, t ^ (-1-(1+delta L))) ≤ 1/a := by
  have ha' : 0 < a := by linarith
  have hp : 0 < L := by linarith
  have hd : 0 < delta L := by unfold delta; positivity
  rw [powerIntegral ha' hab (by linarith : 0 < 1+delta L)]
  apply (div_le_iff₀ (by linarith : 0 < 1 + delta L)).mpr
  rw [show -(1+delta L) = (-1 : ℝ) + -delta L by ring, rpow_add ha', rpow_neg_one]
  have hm := mul_le_mul_of_nonneg_left (negPow_le_one ha hd.le) (inv_nonneg.mpr ha'.le)
  simp only [mul_one] at hm
  have hn : 0 ≤ b ^ ((-1:ℝ) + -delta L) := Real.rpow_nonneg (ha'.trans_le hab).le _
  rw [one_div, mul_add, mul_one]
  linarith [mul_nonneg (inv_nonneg.mpr ha'.le) hd.le]

private theorem slow_log_bound {a b d : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) :
    (∫ t in a..b, t ^ (-1-d)) ≤ log b - log a := by
  have ha' : 0 < a := by linarith
  have hi : (∫ t in a..b, t ^ (-1 : ℝ)) = log b - log a := by
    simp only [rpow_neg_one]
    rw [integral_inv]
    · rw [log_div (ha'.trans_le hab).ne' ha'.ne']
    · rw [uIcc_of_le hab]; intro h; linarith [h.1]
  rw [← hi]
  apply intervalIntegral.integral_mono_on hab
    (powerContinuous ha' hab _).intervalIntegrable
    (powerContinuous ha' hab _).intervalIntegrable
  intro t ht
  have htp : 0 < t := ha'.trans_le ht.1
  rw [sub_eq_add_neg, rpow_add htp, rpow_neg_one]
  simpa using mul_le_mul_of_nonneg_left (negPow_le_one (ha.trans ht.1) hd) (inv_nonneg.mpr htp.le)

theorem transition_bounds {L : ℝ} (hL : 1024 ≤ L) :
    0 ≤ transitionMass L ∧ transitionMass L ≤ 2*L := by
  have hp : 0 < L := by linarith
  have hspos : 0 < S := by unfold S; positivity
  have hd : 0 < delta L := by unfold delta; positivity
  have hcoef : 0 ≤ (L^2-1)*S/L := by
    have : 0 ≤ L^2-1 := by nlinarith
    positivity
  have hab := (scale_orders hL).2.1
  unfold transitionMass
  rw [tail_formula hL le_rfl hab]
  constructor
  · exact add_nonneg (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab fun t ht =>
      rpow_nonneg (hspos.trans_le ht.1).le _))
      (mul_nonneg hcoef (intervalIntegral.integral_nonneg hab fun t ht => rpow_nonneg (hspos.trans_le ht.1).le _))
  · have h1 := mul_le_mul_of_nonneg_left (slow_log_bound one_le_S hab hd.le)
      (show 0 ≤ 1/L by positivity)
    have h2 := mul_le_mul_of_nonneg_left (fast_bound hL one_le_S hab) hcoef
    have hR : log (R L) - log S = 2*log L := by
      unfold R
      rw [log_mul (by positivity) hspos.ne', log_pow]
      ring
    rw [hR] at h1
    have ha : (1/L) * (2*log L) ≤ L := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hp]
      nlinarith [log_le_sub_one_of_pos hp]
    have hb : ((L^2-1)*S/L) * (1/S) ≤ L := by
      calc
        _ = (L^2-1)/L := by field_simp
        _ ≤ _ := (div_le_iff₀ hp).mpr (by nlinarith)
    linarith

theorem outer_bounds {L : ℝ} (hL : 1024 ≤ L) :
    (1125/16:ℝ)*L ≤ outerMass L ∧ outerMass L ≤ 100*L+1/L := by
  have hp : 0 < L := by linarith
  have hd : 0 < delta L := by unfold delta; positivity
  have hspos : 0 < S := by unfold S; positivity
  have ho := scale_orders hL
  have hR1 : 1 ≤ R L := ho.1.trans ho.2.1
  have hR0 : 0 < R L := by linarith
  have hcoef : 0 ≤ (L^2-1)*S/L := by
    have : 0 ≤ L^2-1 := by nlinarith
    positivity
  have hex : (T L) ^ (-delta L) = (R L) ^ (-delta L) * exp (-4) := by
    unfold T
    rw [mul_rpow hR0.le (exp_pos _).le, rpow_def_of_pos (exp_pos _), log_exp]
    congr 2
    field_simp
  have hcalc : (1/L) * (∫ t in R L..T L, t ^ (-1-delta L)) =
      100*L * ((R L)^(-delta L) * (1 - exp (-4))) := by
    rw [powerIntegral hR0 ho.2.2 hd, hex]
    unfold delta
    field_simp
  have hpow : 3/4 ≤ (R L)^(-delta L) := by
    rw [rpow_def_of_pos hR0, mul_neg]
    linarith [one_sub_le_exp_neg (log (R L) * delta L), exponent_bound hL,
      show log (R L) * delta L = delta L * log (R L) by ring]
  have hexp : (15/16 : ℝ) ≤ 1 - exp (-4) := by
    have h1 : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have h4 : 16 ≤ exp 4 := by
      calc
        (16:ℝ) = (2:ℝ)^4 := by norm_num
        _ ≤ (exp 1)^4 := pow_le_pow_left₀ (by norm_num) h1 4
        _ = exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 16) h4
    rw [exp_neg, ← one_div]
    linarith
  unfold outerMass
  rw [tail_formula hL ho.2.1 ho.2.2, hcalc]
  constructor
  · have h := mul_le_mul hpow hexp (by norm_num : (0:ℝ) ≤ 15/16)
      (rpow_nonneg hR0.le _)
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 100*L by positivity)
    have hnn := intervalIntegral.integral_nonneg (μ := volume) ho.2.2
      (fun t ht => rpow_nonneg (hR0.trans_le ht.1).le (-(1:ℝ) - (1+delta L)))
    linarith [mul_nonneg hcoef hnn]
  · have he0 := (exp_pos (-4 : ℝ)).le
    have h := mul_le_mul (negPow_le_one hR1 hd.le)
      (show 1 - exp (-4) ≤ (1:ℝ) by linarith) (by linarith : 0 ≤ 1-exp (-4)) zero_le_one
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 100*L by positivity)
    have hfast := mul_le_mul_of_nonneg_left (fast_bound hL hR1 ho.2.2) hcoef
    have hf : ((L^2-1)*S/L) * (1/R L) ≤ 1/L := by
      have hk : ((L^2-1)*S/L) ≤ R L / L := by
        apply div_le_div_of_nonneg_right _ hp.le
        unfold R
        linarith
      calc
        _ ≤ (R L / L) * (1/R L) := mul_le_mul_of_nonneg_right hk (by positivity)
        _ = _ := by field_simp
    linarith

theorem total_mass_eq {L : ℝ} (hL : 1024 ≤ L) :
    totalMass L = innerMass L + transitionMass L + outerMass L := by
  obtain ⟨h1, h2, h3⟩ := scale_orders hL
  unfold totalMass innerMass transitionMass outerMass
  rw [intervalIntegral.integral_add_adjacent_intervals,
    intervalIntegral.integral_add_adjacent_intervals]
  all_goals first | exact (scaleContinuous (by linarith) (by assumption)).intervalIntegrable |
    exact (scaleContinuous (by linarith) (h1.trans h2)).intervalIntegrable

theorem mass_probabilities {L : ℝ} (hL : 1024 ≤ L) :
    0 < totalMass L ∧ (1/3:ℝ) < innerMass L / totalMass L ∧
      (1/3:ℝ) < outerMass L / totalMass L := by
  have hp : 0 < L := by linarith
  have hi := inner_bounds hL
  have hb := transition_bounds hL
  have ho := outer_bounds hL
  have he := total_mass_eq hL
  have hL' : 1/L ≤ L := (div_le_iff₀ hp).mpr (by nlinarith)
  have hz : 0 < totalMass L := by linarith [hi.1,hb.1,ho.1]
  have htotal : totalMass L ≤ 203*L := by linarith [hi.2,hb.2,ho.2]
  exact ⟨hz, (lt_div_iff₀ hz).mpr (by linarith [hi.1]),
    (lt_div_iff₀ hz).mpr (by linarith [ho.1])⟩

end ReverseEntropy

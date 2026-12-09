import ReverseEntropyShannon
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Real Set MeasureTheory
open scoped BigOperators

noncomputable section
namespace ReverseEntropy

def ShannonDensity.law (f : ShannonDensity) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f.density x))

theorem ShannonDensity.law_probability (f : ShannonDensity) : IsProbabilityMeasure f.law := by
  constructor
  unfold ShannonDensity.law
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have he := integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall f.nonnegative) f.integrable.aestronglyMeasurable
  rw [f.mass_one] at he
  exact (ENNReal.toReal_eq_toReal_iff' f.integrable.lintegral_lt_top.ne
    ENNReal.one_ne_top).mp (by simpa using he.symm)

private theorem law_noAtoms (f : ShannonDensity) : NullSingletonClass f.law := by
  constructor
  intro x
  exact (withDensity_absolutelyContinuous _ _) (measure_singleton x (μ := volume))

def MorePeaked (u w : ShannonDensity) : Prop :=
  ∀ r : ℝ, 0 ≤ r → w.law (Icc (-r) r) ≤ u.law (Icc (-r) r)

private theorem measure_radial_sublevel {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ]
    (hpeak : ∀ r : ℝ, 0 ≤ r → ν (Icc (-r) r) ≤ μ (Icc (-r) r))
    {g : ℝ → ℝ} (hg : MonotoneOn g (Ici 0)) (t : ℝ) :
    ν {x | g |x| ≤ t} ≤ μ {x | g |x| ≤ t} := by
  let E : Set ℝ := {x | g |x| ≤ t}
  let A : Set ℝ := {r | 0 ≤ r ∧ g r ≤ t}
  change ν E ≤ μ E
  by_cases hne : A.Nonempty
  · by_cases hb : BddAbove A
    · let r := sSup A
      obtain ⟨s, hs⟩ := hne
      have hr : 0 ≤ r := hs.1.trans (le_csSup hb hs)
      have hupper : E ⊆ Icc (-r) r := fun x hx => abs_le.mp (le_csSup hb ⟨abs_nonneg x, hx⟩)
      have hlower : Ioo (-r) r ⊆ E := by
        intro x hx
        obtain ⟨v, hv, hlt⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨s, hs⟩) (abs_lt.mpr hx)
        exact (hg (abs_nonneg x) hv.1 hlt.le).trans hv.2
      calc
        _ ≤ ν (Icc (-r) r) := measure_mono hupper
        _ ≤ μ (Icc (-r) r) := hpeak r hr
        _ = μ (Ioo (-r) r) := (measure_congr Ioo_ae_eq_Icc).symm
        _ ≤ _ := measure_mono hlower
    · have he : E = univ := by
        apply Set.eq_univ_of_forall
        intro x
        obtain ⟨r, hr, hx⟩ := not_bddAbove_iff.mp hb |x|
        exact (hg (abs_nonneg x) hr.1 hx.le).trans hr.2
      simp [he]
  · have he : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      hne ⟨|x|, abs_nonneg x, hx⟩
    simp [he]

/-- Centered interval comparison implies comparison of expectations of bounded
increasing radial test functions. -/
theorem radial_expectation_le {u w : ShannonDensity} (hp : MorePeaked u w)
    {g : ℝ → ℝ} (hm : Measurable g) (hg : MonotoneOn g (Ici 0))
    (hn : ∀ x, 0 ≤ g |x|) {B : ℝ} (hB : ∀ x, g |x| ≤ B) :
    (∫ x, g |x| ∂u.law) ≤ ∫ x, g |x| ∂w.law := by
  let := u.law_probability
  let := w.law_probability
  let := law_noAtoms u
  let k : ℝ → ℝ := fun x => g |x|
  have hk : Measurable k := hm.comp continuous_abs.measurable
  have hInt (m : Measure ℝ) [IsProbabilityMeasure m] : Integrable k m := by
    have hb : ∀ᵐ x ∂m, ‖k x‖ ≤ B := Filter.Eventually.of_forall fun x => by
      simpa [k, Real.norm_eq_abs, abs_of_nonneg (hn x)] using hB x
    simpa only [mul_one] using
      (integrable_const (1:ℝ) : Integrable (fun _ : ℝ => (1:ℝ)) m).bdd_mul hk.aestronglyMeasurable hb
  have hμ (m : Measure ℝ) :
      (∫ x, k x ∂m) = (∫⁻ x in Ioi 0, m {y | x < k y}).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn)
      hk.aestronglyMeasurable, lintegral_eq_lintegral_meas_lt m
        (Filter.Eventually.of_forall hn) hk.aemeasurable]
  change (∫ x, k x ∂u.law) ≤ ∫ x, k x ∂w.law
  rw [hμ u.law, hμ w.law]
  apply ENNReal.toReal_mono
  · rw [← lintegral_eq_lintegral_meas_lt w.law (Filter.Eventually.of_forall hn) hk.aemeasurable]
    exact (hInt w.law).lintegral_lt_top.ne
  · apply lintegral_mono
    intro t
    have hs : MeasurableSet {x | k x ≤ t} := measurableSet_le hk measurable_const
    have hsub : w.law {x | k x ≤ t} ≤ u.law {x | k x ≤ t} :=
      measure_radial_sublevel hp hg t
    have he : {x | t < k x} = {x | k x ≤ t}ᶜ := by ext x; simp
    dsimp only
    rw [he, measure_compl hs (measure_ne_top _ _), measure_compl hs (measure_ne_top _ _),
      measure_univ, measure_univ]
    exact tsub_le_tsub_left hsub _

private theorem integral_law (f : ShannonDensity) (g : ℝ → ℝ) :
    (∫ x, g x ∂f.law) = ∫ x, f.density x * g x := by
  unfold ShannonDensity.law
  rw [integral_withDensity_eq_integral_toReal_smul₀
    f.integrable.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal, f.nonnegative, smul_eq_mul]

/-- A bounded, radially decreasing comparison density orders Shannon entropy
under centered-interval peakedness. The logarithm is regularized before use. -/
theorem peakedness_orders_entropy {u w : ShannonDensity} (hp : MorePeaked u w)
    (hm : Measurable w.density) (heven : ∀ x, w.density |x| = w.density x)
    (hanti : AntitoneOn w.density (Ici 0))
    {A B : ℝ} (hsupp : ∀ x ∉ Icc (-A) A, u.density x = 0)
    (hwB : ∀ x, w.density x ≤ B) : h u ≤ h w := by
  let K : Set ℝ := Icc (-A) A
  let m := (volume : Measure ℝ).real K
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := (w.nonnegative 0).trans (hwB 0)
  suffices he : ∀ ε > (0:ℝ), h u ≤ h w + m*ε by
    by_contra! hbad
    let ε := (h u - h w) / (2*(m+1))
    have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by linarith)
    have hr := he ε hε
    have hsmall : m*ε < h u - h w := by
      unfold ε
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by linarith : 0 < 2*(m+1))).mpr
      nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hbad.le)]
    linarith
  intro ε hε
  let c := log (B+ε)
  let g := fun x => c - log (w.density x+ε)
  have hwp (x) : 0 < w.density x+ε := by linarith [w.nonnegative x]
  have hg (x) : 0 ≤ g x := sub_nonneg.mpr
    (log_le_log (hwp x) (add_le_add_left (hwB x) ε))
  have hgB (x) : g x ≤ c - log ε := sub_le_sub_left
    (log_le_log hε (by linarith [w.nonnegative x])) c
  have hgm : Measurable g := measurable_const.sub ((hm.add measurable_const).log)
  have hgm' : MonotoneOn g (Ici 0) := by
    intro x hx y hy hxy
    exact sub_le_sub_left (log_le_log (hwp y) (add_le_add_left (hanti hx hy hxy) ε)) _
  have hgEven (x) : g |x| = g x := by simp only [g, heven]
  have hord := radial_expectation_le hp hgm hgm' (fun x => hg |x|) (fun x => hgB |x|)
  simp only [hgEven] at hord
  rw [integral_law, integral_law] at hord
  have hInt (f : ShannonDensity) : Integrable (fun x => f.density x * g x) :=
    f.integrable.mul_bdd hgm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hg x)] using hgB x)
  let F (f : ShannonDensity) (x : ℝ) := f.density x * g x - c * f.density x
  have hFI (f : ShannonDensity) : Integrable (F f) := (hInt f).sub (f.integrable.const_mul c)
  have hFE (f : ShannonDensity) : (∫ x, F f x) = (∫ x, f.density x*g x)-c := by
    unfold F
    rw [integral_sub (hInt f) (f.integrable.const_mul c), integral_const_mul, f.mass_one, mul_one]
  let e : ℝ → ℝ := K.indicator (fun _ => ε)
  have hEI : Integrable e := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const measure_Icc_lt_top.ne)
  have hEE : (∫ x, e x) = m*ε := integral_indicator_const ε measurableSet_Icc
  have hU : h u ≤ ∫ x, (F u x + w.density x + e x - u.density x) := by
    apply integral_mono u.integrable_entropy (((hFI u).add w.integrable).add hEI |>.sub u.integrable)
    intro x
    change negMulLog (u.density x) ≤ F u x + w.density x + e x - u.density x
    by_cases hx : u.density x = 0
    · have hen : 0 ≤ e x := indicator_nonneg (fun _ _ => hε.le) x
      simp [F, hx]
      linarith [w.nonnegative x]
    · have hx0 : 0 < u.density x := lt_of_le_of_ne (u.nonnegative x) (Ne.symm hx)
      have hxK : x ∈ K := by by_contra hk; exact hx (hsupp x hk)
      have heq : e x = ε := indicator_of_mem hxK _
      have hsc := log_le_sub_one_of_pos (div_pos (hwp x) hx0)
      rw [log_div (hwp x).ne' hx] at hsc
      have hsc' := mul_le_mul_of_nonneg_right hsc hx0.le
      simp only [sub_mul, div_mul_cancel₀ _ hx, one_mul] at hsc'
      unfold F g negMulLog
      rw [heq]
      linarith only [hsc',show u.density x * (c-log (w.density x+ε))-c*u.density x =
        -log (w.density x+ε)*u.density x by ring]
  have hW : (∫ x, F w x) ≤ h w := by
    apply integral_mono (hFI w) w.integrable_entropy
    intro x
    change F w x ≤ negMulLog (w.density x)
    by_cases hx : w.density x = 0
    · simp [F,hx]
    · have hx0 : 0 < w.density x := lt_of_le_of_ne (w.nonnegative x) (Ne.symm hx)
      have hlog := log_le_log hx0 (by linarith : w.density x ≤ w.density x+ε)
      have hle := mul_le_mul_of_nonneg_right hlog hx0.le
      unfold F g negMulLog
      linarith only [hle,show w.density x * (c-log (w.density x+ε))-c*w.density x =
        -log (w.density x+ε)*w.density x by ring,
        neg_mul (w.density x) (log (w.density x))]
  change h u ≤ ∫ x, (F u + w.density + e) x - u.density x at hU
  rw [integral_sub (((hFI u).add w.integrable).add hEI) u.integrable, u.mass_one] at hU
  have heval : (∫ x, (F u + w.density + e) x) = (∫ x, F u x) + 1 + m*ε := by
    change (∫ x, (F u + w.density) x + e x) = _
    rw [integral_add ((hFI u).add w.integrable) hEI, hEE]
    change (∫ x, F u x + w.density x) + m*ε = _
    rw [integral_add (hFI u) w.integrable, w.mass_one]
  rw [heval, hFE] at hU
  rw [hFE] at hW
  linarith

end ReverseEntropy

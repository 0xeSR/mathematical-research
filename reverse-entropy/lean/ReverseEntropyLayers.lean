import ReverseEntropyDensity
import ReverseEntropyMass
import Mathlib.MeasureTheory.Integral.Prod

open Real Set MeasureTheory
open scoped Interval

noncomputable section
namespace ReverseEntropy

def sectionWeight (L t : ℝ) : ℝ := beta L * t^(-beta L-1)
def sectionKernel (L : ℝ) (z : ℝ × ℝ) (t : ℝ) : ℝ :=
  (Ici (potential L z)).indicator (sectionWeight L) t

theorem layer_cake_indicator {L : ℝ} (hT : 1 ≤ T L) (z : ℝ × ℝ) :
    rawDensity L z = ∫ t in Icc 1 (T L), sectionKernel L z t := by
  let v := potential L z
  have hv : 1 ≤ v := one_le_potential L z
  change _ = ∫ t in Icc 1 (T L), (Ici v).indicator (sectionWeight L) t
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  rw [layer_cake_identity hT z]
  by_cases hh : v ≤ T L
  · rw [max_eq_right (le_min hv hT), min_eq_left hh, intervalIntegral.integral_of_le hh,
      ← integral_Icc_eq_integral_Ioc]
    have he : Ici v ∩ Icc 1 (T L) = Icc v (T L) := by
      ext t
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hv.trans h.1,h.2⟩⟩
    rw [he]
    rfl
  · rw [max_eq_right (le_min hv hT), min_eq_right (le_of_not_ge hh),
      intervalIntegral.integral_same]
    have he : Ici v ∩ Icc 1 (T L) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun _ h => hh (h.1.trans h.2.2)
    simp [he]

theorem rectangle_volume {L t : ℝ} (hL : 1024 ≤ L) (ht : 1 ≤ t) :
    (volume : Measure (ℝ × ℝ)) {z | potential L z ≤ t} =
      ENNReal.ofReal (4 * width L t * t) := by
  have hp : 0 < L := by linarith
  have hc : 0 ≤ (L^2-1)*S := mul_nonneg (by nlinarith) (by linarith [one_le_S])
  have ht' : 0 ≤ t := by linarith
  have hw : 0 ≤ width L t := le_min (by positivity) (by positivity)
  have e : {z | potential L z ≤ t} =
      Icc (-(width L t)) (width L t) ×ˢ Icc (-t) t := by
    ext z
    simp only [Set.mem_ofPred_eq, sublevel_rect L t hp ht, abs_le, Set.mem_prod, Set.mem_Icc]
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (show 0 ≤ width L t - -width L t by linarith)]
  congr 1
  ring

def layerENN (L : ℝ) (z : ℝ × ℝ) (t : ℝ) : ENNReal := ENNReal.ofReal (sectionKernel L z t)

theorem layerENN_measurable (L : ℝ) : Measurable (Function.uncurry (layerENN L)) := by
  have hm : MeasurableSet {q : (ℝ × ℝ) × ℝ | potential L q.1 ≤ q.2} :=
      measurableSet_le ((continuous_potential L).measurable.comp measurable_fst) measurable_snd
  have hw : Measurable (sectionWeight L) := by unfold sectionWeight; fun_prop
  exact ((hw.comp measurable_snd).indicator hm).ennreal_ofReal

theorem lintegral_layerENN {L : ℝ} (hT : 1 ≤ T L) (z : ℝ × ℝ) :
    (∫⁻ t in Icc 1 (T L), layerENN L z t) = ENNReal.ofReal (rawDensity L z) := by
  have hb : 0 < beta L := by unfold beta delta; positivity
  let ν : Measure ℝ := volume.restrict (Icc 1 (T L))
  have hfun : ContinuousOn (sectionWeight L) (Icc 1 (T L)) := by
    apply ContinuousOn.const_mul
    intro x hx
    exact (Real.continuousAt_rpow_const x _ (Or.inl (by linarith [hx.1]))).continuousWithinAt
  have hi : Integrable (sectionKernel L z) ν := by
    apply Integrable.indicator _ measurableSet_Ici
    exact hfun.integrableOn_Icc
  have hn : 0 ≤ᵐ[ν] sectionKernel L z := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    exact Filter.Eventually.of_forall fun t ht => by
      by_cases hx : t ∈ Ici (potential L z)
      · rw [sectionKernel, indicator_of_mem hx]
        exact mul_nonneg hb.le (rpow_nonneg (by linarith [ht.1]) _)
      · simp [sectionKernel, indicator_of_notMem hx]
  change (∫⁻ t, ENNReal.ofReal (sectionKernel L z t) ∂ν) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact congrArg ENNReal.ofReal (layer_cake_indicator hT z).symm

private theorem layerENN_slice (L t : ℝ) (A : Set (ℝ × ℝ)) :
    (∫⁻ z in A, layerENN L z t) = ENNReal.ofReal (sectionWeight L t) *
      (volume : Measure (ℝ × ℝ)) (A ∩ {z | potential L z ≤ t}) := by
  have hS : MeasurableSet {z | potential L z ≤ t} :=
    measurableSet_le (continuous_potential L).measurable measurable_const
  have he : (fun z => layerENN L z t) = ({z | potential L z ≤ t}).indicator
      (fun _ => ENNReal.ofReal (sectionWeight L t)) := by
    funext z
    by_cases hz : potential L z ≤ t <;> simp [layerENN,sectionKernel,hz]
  rw [he, lintegral_indicator_const hS, Measure.restrict_apply hS, inter_comm]

theorem raw_layer_measure {L : ℝ} (hT : 1 ≤ T L) (A : Set (ℝ × ℝ)) :
    (∫⁻ z in A, ENNReal.ofReal (rawDensity L z)) =
      ∫⁻ t in Icc 1 (T L), ENNReal.ofReal (sectionWeight L t) *
        (volume : Measure (ℝ × ℝ)) (A ∩ {z | potential L z ≤ t}) := by
  simp_rw [← lintegral_layerENN hT]
  rw [lintegral_lintegral_swap (layerENN_measurable L).aemeasurable]
  exact lintegral_congr (fun t => layerENN_slice L t A)

/-- A translated interval cannot capture more mass of a centered uniform
distribution than the centered interval of the same length. -/
theorem centered_uniform_interval {a r : ℝ} (y : ℝ) :
    (volume : Measure ℝ) (Icc (-a) a ∩ Icc (-r-y) (r-y)) ≤
      volume (Icc (-a) a ∩ Icc (-r) r) := by
  by_cases hr : r ≤ a
  · have hsub : Icc (-r) r ⊆ Icc (-a) a := Icc_subset_Icc (by linarith) hr
    rw [inter_eq_right.mpr hsub]
    refine (measure_mono inter_subset_right).trans ?_
    rw [Real.volume_Icc, Real.volume_Icc]
    rw [show r-y-(-r-y) = r-(-r) by ring]
  · have hsub : Icc (-a) a ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) (by linarith)
    rw [inter_eq_left.mpr hsub]
    exact measure_mono inter_subset_left

theorem rectangle_diagonal_le_first (a b r : ℝ) :
    (volume : Measure (ℝ × ℝ))
      ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Icc (-r) r ∩ Icc (-a) a ×ˢ Icc (-b) b) ≤
    volume (Prod.fst ⁻¹' Icc (-r) r ∩ Icc (-a) a ×ˢ Icc (-b) b) := by
  let D := (fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Icc (-r) r ∩ Icc (-a) a ×ˢ Icc (-b) b
  let X := Prod.fst ⁻¹' Icc (-r) r ∩ Icc (-a) a ×ˢ Icc (-b) b
  have hm : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := by fun_prop
  have hd : MeasurableSet D := (hm measurableSet_Icc).inter (measurableSet_Icc.prod measurableSet_Icc)
  have hx : MeasurableSet X := (measurable_fst measurableSet_Icc).inter (measurableSet_Icc.prod measurableSet_Icc)
  change (volume : Measure (ℝ × ℝ)) D ≤ volume X
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hd, Measure.prod_apply_symm hx]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ Icc (-b) b
  · have hd' : (fun x => (x,y)) ⁻¹' D = Icc (-a) a ∩ Icc (-r-y) (r-y) := by
      ext x
      simp only [D, mem_preimage, mem_inter_iff, mem_prod, hy, and_true, mem_Icc]
      constructor
      · rintro ⟨⟨h1,h2⟩, hx⟩
        exact ⟨hx, by linarith, by linarith⟩
      · rintro ⟨hx,h1,h2⟩
        exact ⟨⟨by linarith, by linarith⟩, hx⟩
    have hx' : (fun x => (x,y)) ⁻¹' X = Icc (-a) a ∩ Icc (-r) r := by
      ext x
      simp only [X, mem_preimage, mem_inter_iff, mem_prod, hy, true_and, and_comm]
    change volume ((fun x => (x,y)) ⁻¹' D) ≤ volume ((fun x => (x,y)) ⁻¹' X)
    rw [hd', hx']
    exact centered_uniform_interval y
  · have hd' : (fun x => (x,y)) ⁻¹' D = ∅ := by
      ext x
      simp only [D, mem_preimage, mem_inter_iff, mem_prod, hy, and_false, notMem_empty]
    change volume ((fun x => (x,y)) ⁻¹' D) ≤ _
    rw [hd', measure_empty]
    exact bot_le

theorem rectangle_diagonal_le_second (a b r : ℝ) :
    (volume : Measure (ℝ × ℝ))
      ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Icc (-r) r ∩ Icc (-a) a ×ˢ Icc (-b) b) ≤
    volume (Prod.snd ⁻¹' Icc (-r) r ∩ Icc (-a) a ×ˢ Icc (-b) b) := by
  let D := (fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Icc (-r) r ∩ Icc (-b) b ×ˢ Icc (-a) a
  let X := Prod.fst ⁻¹' Icc (-r) r ∩ Icc (-b) b ×ˢ Icc (-a) a
  have hm : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := by fun_prop
  have hd : MeasurableSet D := (hm measurableSet_Icc).inter (measurableSet_Icc.prod measurableSet_Icc)
  have hx : MeasurableSet X := (measurable_fst measurableSet_Icc).inter (measurableSet_Icc.prod measurableSet_Icc)
  have hp : MeasurePreserving (@Prod.swap ℝ ℝ) (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have hd' : Prod.swap ⁻¹' D =
      (fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Icc (-r) r ∩ Icc (-a) a ×ˢ Icc (-b) b := by
    ext z
    simp [D, add_comm, and_comm]
  have hx' : Prod.swap ⁻¹' X = Prod.snd ⁻¹' Icc (-r) r ∩ Icc (-a) a ×ˢ Icc (-b) b := by
    ext z
    simp [X,and_comm]
  rw [← hd', ← hx', hp.measure_preimage hd.nullMeasurableSet,
    hp.measure_preimage hx.nullMeasurableSet]
  exact rectangle_diagonal_le_first b a r

/-- Tonelli computes the mass of the proposed planar density exactly. -/
theorem rawMass_formula {L : ℝ} (hL : 1024 ≤ L) :
    (∫ z : ℝ × ℝ, rawDensity L z) = 4 * beta L * totalMass L := by
  have hp : 0 < L := by linarith
  have hb : 0 < beta L := by unfold beta delta; positivity
  obtain ⟨hS,hR,hT'⟩ := scale_orders hL
  have hT : 1 ≤ T L := hS.trans (hR.trans hT')
  let ν : Measure ℝ := volume.restrict (Icc 1 (T L))
  let μ : Measure (ℝ × ℝ) := volume
  let K := layerENN L
  have hkm : Measurable (Function.uncurry K) := layerENN_measurable L
  have hKz (z : ℝ × ℝ) : ∫⁻ t, K z t ∂ν = ENNReal.ofReal (rawDensity L z) :=
    lintegral_layerENN hT z
  have hKt {t : ℝ} (ht : t ∈ Icc 1 (T L)) :
      ∫⁻ z, K z t ∂μ = ENNReal.ofReal (4 * beta L * scaleWeight L t) := by
    change (∫⁻ z, layerENN L z t) = _
    rw [← setLIntegral_univ, layerENN_slice L t univ, univ_inter,
      rectangle_volume hL ht.1,
      ← ENNReal.ofReal_mul (show 0 ≤ sectionWeight L t from
        mul_nonneg hb.le (rpow_nonneg (by linarith [ht.1]) _))]
    congr 1
    unfold sectionWeight scaleWeight
    rw [show -beta L - 1 = -1 + -beta L by ring, rpow_add (by linarith [ht.1]), rpow_neg_one]
    have htne : t ≠ 0 := by linarith [ht.1]
    field_simp [htne]
  have hI : Integrable (rawDensity L) μ :=
    (continuous_rawDensity L).integrable_of_hasCompactSupport (compact_rawDensity hp hT)
  have hsc : ContinuousOn (fun t => 4 * beta L * scaleWeight L t) (Icc 1 (T L)) := by
    apply ContinuousOn.const_mul
    unfold scaleWeight
    apply ContinuousOn.mul
    · unfold width
      fun_prop
    · intro x hx
      exact (Real.continuousAt_rpow_const x _ (Or.inl (by linarith [hx.1]))).continuousWithinAt
  have hnn : 0 ≤ᵐ[ν] (fun t => 4 * beta L * scaleWeight L t) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    exact Filter.Eventually.of_forall fun t ht => by
      unfold scaleWeight width
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have hcoef : 0 ≤ (L^2-1)*S := mul_nonneg (by nlinarith) (by linarith [one_le_S])
      exact mul_nonneg (by positivity) (mul_nonneg
        (le_min (by positivity) (by positivity)) (rpow_nonneg ht0 _))
  have hJ : Integrable (fun t => 4 * beta L * scaleWeight L t) ν := hsc.integrableOn_Icc
  have hEq :
      ENNReal.ofReal (∫ z, rawDensity L z ∂μ) =
        ENNReal.ofReal (∫ t, 4 * beta L * scaleWeight L t ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ => le_max_right _ _),
      ofReal_integral_eq_lintegral_ofReal hJ hnn]
    calc
      _ = ∫⁻ z, ∫⁻ t, K z t ∂ν ∂μ := lintegral_congr fun z => (hKz z).symm
      _ = ∫⁻ t, ∫⁻ z, K z t ∂μ ∂ν := lintegral_lintegral_swap hkm.aemeasurable
      _ = _ := setLIntegral_congr_fun measurableSet_Icc (fun _ ht => hKt ht)
  have he : (∫ t, 4 * beta L * scaleWeight L t ∂ν) = 4*beta L*totalMass L := by
    unfold ν totalMass
    rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc, integral_const_mul]
  rw [he] at hEq
  have hm : 0 ≤ totalMass L := (mass_probabilities hL).1.le
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ => le_max_right _ _) (by positivity)).mp hEq

end ReverseEntropy

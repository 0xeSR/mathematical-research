import ReverseEntropyKernels

open Real Set MeasureTheory
open scoped BigOperators

noncomputable section
namespace ReverseEntropy

private theorem integrable_bounded_support {g : ℝ → ℝ} (hm : Measurable g)
    {A B : ℝ} (hg : ∀ x, ‖g x‖ ≤ B) (hz : ∀ x ∉ Icc (-A) A, g x = 0) :
    Integrable g := by
  apply (integrableOn_iff_integrable_of_support_subset (s := Icc (-A) A)
    (f := g) (fun x hx => by by_contra h; exact hx (hz x h))).mp
  exact IntegrableOn.of_bound (Real.volume_Icc.trans_lt ENNReal.ofReal_lt_top)
    hm.aestronglyMeasurable B (Filter.Eventually.of_forall hg)

def normalizedProfile (L : ℝ) (i : Axis) (J : Set ℝ) (N s : ℝ) : ℝ :=
  (rawProfile L i J s).toReal / N

theorem normalizedProfile_measurable (L : ℝ) (i : Axis) (J : Set ℝ) (N : ℝ) :
    Measurable (normalizedProfile L i J N) :=
  (rawProfile_measurable L i J).ennreal_toReal.div_const N

theorem normalizedProfile_ofReal {L : ℝ} (hL : 1024 ≤ L)
    (i : Axis) {J : Set ℝ} (hJ : MeasurableSet J) (hJsub : J ⊆ Icc 1 (T L))
    {N : ℝ} (hN : 0 < N) (s : ℝ) :
    ENNReal.ofReal (normalizedProfile L i J N s) =
      (ENNReal.ofReal N)⁻¹ * rawProfile L i J s := by
  rw [normalizedProfile, ENNReal.ofReal_div_of_pos hN,
    ENNReal.ofReal_toReal (rawProfile_finite hL hJ hJsub i s), div_eq_mul_inv, mul_comm]

theorem normalizedProfile_bounded {L : ℝ} (hL : 1024 ≤ L)
    (i : Axis) {J : Set ℝ} (hJ : MeasurableSet J) (hJsub : J ⊆ Icc 1 (T L))
    {N : ℝ} (hN : 0 < N) :
    ∃ B : ℝ, ∀ s, 0 ≤ normalizedProfile L i J N s ∧ normalizedProfile L i J N s ≤ B := by
  let C := (ENNReal.ofReal (beta L) * ENNReal.ofReal (2*((L+1)*T L))) *
        (volume : Measure ℝ) (Icc 1 (T L))
  have hC : C ≠ ⊤ := by
    dsimp [C]
    rw [Real.volume_Icc]
    exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top).ne
  refine ⟨C.toReal / N, fun s => ⟨div_nonneg ENNReal.toReal_nonneg hN.le, ?_⟩⟩
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hC (rawProfile_bound hL hJ hJsub i s)) hN.le

theorem normalizedProfile_support {L : ℝ} (hL : 1024 ≤ L)
    (i : Axis) {J : Set ℝ} (hJ : MeasurableSet J) (hJsub : J ⊆ Icc 1 (T L))
    (N : ℝ) {s : ℝ} (hs : s ∉ Icc (-((L+1)*T L)) ((L+1)*T L)) :
    normalizedProfile L i J N s = 0 := by
  change ¬ (-((L+1)*T L) ≤ s ∧ s ≤ (L+1)*T L) at hs
  rw [← abs_le, not_le] at hs
  rw [normalizedProfile, rawProfile_zero hL hJ hJsub i hs]
  simp

def profileDensity {L : ℝ} (hL : 1024 ≤ L) (i : Axis) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsub : J ⊆ Icc 1 (T L))
    {N : ℝ} (hN : 0 < N) (hmass : ∫⁻ s, rawProfile L i J s = ENNReal.ofReal N) :
    ShannonDensity := by
  let f := normalizedProfile L i J N
  let B := Classical.choose (normalizedProfile_bounded hL i hJ hJsub hN)
  have hB := Classical.choose_spec (normalizedProfile_bounded hL i hJ hJsub hN)
  have hf := normalizedProfile_measurable L i J N
  have hu : ∀ s, 0 ≤ f s := fun s => (hB s).1
  have hz (s) (hs : s ∉ Icc (-((L+1)*T L)) ((L+1)*T L)) : f s = 0 :=
    normalizedProfile_support hL i hJ hJsub N hs
  have hi : Integrable f :=
    integrable_bounded_support hf (fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (hu s)]; exact (hB s).2) hz
  refine ⟨f,hu,hi,?_,?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hu) hf.aestronglyMeasurable]
    simp_rw [f, normalizedProfile_ofReal hL i hJ hJsub hN]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by simpa using hN)),
      hmass, ENNReal.inv_mul_cancel (by simpa using hN) ENNReal.ofReal_ne_top]
    simp
  · have hB0 : 0 ≤ B := (hu 0).trans (hB 0).2
    obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) B)).exists_bound_of_continuousOn
      Real.continuous_negMulLog.continuousOn
    exact integrable_bounded_support (A := (L+1)*T L) (Real.continuous_negMulLog.measurable.comp hf)
      (fun s => hC (f s) (hB s)) (fun s hs => by simp [hz s hs])

theorem profileDensity_law {L : ℝ} (hL : 1024 ≤ L) (i : Axis) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsub : J ⊆ Icc 1 (T L)) {N : ℝ} (hN : 0 < N)
    (hmass : ∫⁻ s, rawProfile L i J s = ENNReal.ofReal N)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (profileDensity hL i hJ hJsub hN hmass).law A =
      (ENNReal.ofReal N)⁻¹ *
        ∫⁻ t in J, ENNReal.ofReal (sectionWeight L t) *
          (volume : Measure (ℝ × ℝ)) (i.project ⁻¹' A ∩ box (width L t) t) := by
  rw [ShannonDensity.law, withDensity_apply _ hA]
  change (∫⁻ s in A, ENNReal.ofReal (normalizedProfile L i J N s)) = _
  simp_rw [normalizedProfile_ofReal hL i hJ hJsub hN]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by simpa using hN)), rawProfile_law L i J hJ hA]

theorem normalizedProfile_abs (L : ℝ) (J : Set ℝ) (N s : ℝ) :
    normalizedProfile L .diagonal J N |s| = normalizedProfile L .diagonal J N s := by
  unfold normalizedProfile rawProfile projectedKernel
  simp_rw [diagonalProfile_abs]

theorem normalizedProfile_antitone {L : ℝ} (hL : 1024 ≤ L) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsub : J ⊆ Icc 1 (T L)) {N : ℝ} (hN : 0 < N) :
    AntitoneOn (normalizedProfile L .diagonal J N) (Ici 0) := by
  intro s hs t ht hst
  apply div_le_div_of_nonneg_right _ hN.le
  apply ENNReal.toReal_mono (rawProfile_finite hL hJ hJsub .diagonal s)
  apply lintegral_mono
  intro q
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (diagonalProfile_antitone _ _ hs ht hst)) _

end ReverseEntropy

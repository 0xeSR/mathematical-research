import ReverseEntropyLayers
import ReverseEntropyOrder
import Mathlib.MeasureTheory.Group.Prod

open Real Set MeasureTheory
noncomputable section
namespace ReverseEntropy

inductive Axis | first | second | diagonal

def Axis.project : Axis → (ℝ × ℝ → ℝ)
  | .first => Prod.fst
  | .second => Prod.snd
  | .diagonal => fun z => z.1+z.2

theorem Axis.measurable_project (i : Axis) : Measurable i.project := by
  cases i <;> unfold Axis.project <;> fun_prop

def box (a b : ℝ) : Set (ℝ × ℝ) := Icc (-a) a ×ˢ Icc (-b) b

def boxProfile : Axis → ℝ → ℝ → ℝ → ℝ
  | .first, a, b, s => if |s| ≤ a then 2*b else 0
  | .second, a, b, s => if |s| ≤ b then 2*a else 0
  | .diagonal, a, b, s => max 0 (min (2 * min a b) (a+b-|s|))

theorem boxProfile_measurable (i : Axis) :
    Measurable (fun u : ℝ × (ℝ × ℝ) => boxProfile i u.1 u.2.1 u.2.2) := by
  have h₁ : Measurable (fun u : ℝ × (ℝ × ℝ) => |u.2.2|) := by fun_prop
  cases i
  · unfold boxProfile
    exact Measurable.ite (measurableSet_le h₁ measurable_fst) (by fun_prop) measurable_const
  · unfold boxProfile
    exact Measurable.ite (measurableSet_le h₁ (measurable_fst.comp measurable_snd))
      (by fun_prop) measurable_const
  · unfold boxProfile
    fun_prop

theorem boxProfile_nonnegative (i : Axis) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : ℝ) :
    0 ≤ boxProfile i a b s := by
  cases i <;> simp only [boxProfile]
  · split <;> linarith
  · split <;> linarith
  · exact le_max_left _ _

theorem boxProfile_le (i : Axis) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : ℝ) :
    boxProfile i a b s ≤ 2*(a+b) := by
  cases i <;> simp only [boxProfile]
  · split <;> linarith
  · split <;> linarith
  · exact max_le (by positivity) ((min_le_right _ _).trans (by linarith [abs_nonneg s]))

theorem boxProfile_zero (i : Axis) {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b < |s|) : boxProfile i a b s = 0 := by
  cases i <;> simp only [boxProfile]
  · rw [if_neg (by linarith)]
  · rw [if_neg (by linarith)]
  · exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem diagonalProfile_abs (a b s : ℝ) :
    boxProfile .diagonal a b |s| = boxProfile .diagonal a b s := by
  simp only [boxProfile, abs_abs]

theorem diagonalProfile_antitone (a b : ℝ) :
    AntitoneOn (boxProfile .diagonal a b) (Ici 0) := by
  intro s hs t ht hst
  simp only [boxProfile, abs_of_nonneg (mem_Ici.mp hs), abs_of_nonneg (mem_Ici.mp ht)]
  exact max_le_max_left _ (min_le_min_left _ (by linarith))

private theorem overlap_length (a b s : ℝ) :
    ENNReal.ofReal (min a (s+b) - max (-a) (s-b)) =
      ENNReal.ofReal (boxProfile .diagonal a b s) := by
  rw [boxProfile, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
  congr 1
  simp only [min_def, max_def, abs_eq_max_neg]
  split_ifs <;> linarith

theorem boxProjection_volume (i : Axis) (a b : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (volume : Measure (ℝ × ℝ)) (i.project ⁻¹' A ∩ box a b) =
      ∫⁻ s in A, ENNReal.ofReal (boxProfile i a b s) := by
  cases i with
  | first =>
    have he : Axis.first.project ⁻¹' A ∩ box a b = (A ∩ Icc (-a) a) ×ˢ Icc (-b) b := by
      ext z
      simp only [box, Axis.project, mem_inter_iff, mem_preimage, mem_prod, and_assoc]
    have he' : (fun s => ENNReal.ofReal (boxProfile .first a b s)) =
        (Icc (-a) a).indicator (fun _ => ENNReal.ofReal (2*b)) := by
      funext s
      simp only [boxProfile, indicator_apply, abs_le, mem_Icc]
      split <;> simp
    rw [he, Measure.volume_eq_prod, Measure.prod_prod, he', lintegral_indicator_const measurableSet_Icc,
      Measure.restrict_apply measurableSet_Icc, inter_comm, Real.volume_Icc,
      show b - -b = 2*b by ring, mul_comm]
  | second =>
    have he : Axis.second.project ⁻¹' A ∩ box a b = Icc (-a) a ×ˢ (A ∩ Icc (-b) b) := by
      ext z
      simp only [box, Axis.project, mem_inter_iff, mem_preimage, mem_prod, and_left_comm]
    have he' : (fun s => ENNReal.ofReal (boxProfile .second a b s)) =
        (Icc (-b) b).indicator (fun _ => ENNReal.ofReal (2*a)) := by
      funext s
      simp only [boxProfile, indicator_apply, abs_le, mem_Icc]
      split <;> simp
    rw [he, Measure.volume_eq_prod, Measure.prod_prod, he', lintegral_indicator_const measurableSet_Icc,
      Measure.restrict_apply measurableSet_Icc, inter_comm, Real.volume_Icc,
      show a - -a = 2*a by ring]
  | diagonal =>
    let E : Set (ℝ × ℝ) := {z | z.2 ∈ A ∧ z.1 ∈ Icc (-a) a ∧ z.2-z.1 ∈ Icc (-b) b}
    have hE : MeasurableSet E :=
      (measurable_snd hA).inter ((measurable_fst measurableSet_Icc).inter
        ((measurable_snd.sub measurable_fst) measurableSet_Icc))
    have hpre : (fun z : ℝ × ℝ => (z.1,z.1+z.2)) ⁻¹' E =
        Axis.diagonal.project ⁻¹' A ∩ box a b := by
      ext z
      simp only [E, Axis.project, box, mem_preimage, mem_inter_iff, mem_prod, mem_ofPred_eq,
        add_sub_cancel_left]
    have hpres : MeasurePreserving (fun z : ℝ × ℝ => (z.1,z.1+z.2))
        (volume : Measure (ℝ × ℝ)) volume := by
      rw [Measure.volume_eq_prod]
      exact measurePreserving_prod_add volume volume
    rw [← hpre, hpres.measure_preimage hE.nullMeasurableSet, ← lintegral_indicator hA,
      Measure.volume_eq_prod, Measure.prod_apply_symm hE]
    apply lintegral_congr
    intro s
    by_cases hs : s ∈ A
    · have hslice : (fun x => (x,s)) ⁻¹' E =
          Icc (max (-a) (s-b)) (min a (s+b)) := by
        ext x
        simp only [mem_preimage, E, mem_ofPred_eq, hs, true_and, mem_Icc, max_le_iff, le_min_iff]
        constructor
        · rintro ⟨⟨h1,h2⟩,h3,h4⟩
          exact ⟨⟨h1,by linarith⟩,h2,by linarith⟩
        · rintro ⟨⟨h1,h2⟩,h3,h4⟩
          exact ⟨⟨h1,h3⟩,by linarith,by linarith⟩
      rw [hslice, Real.volume_Icc, indicator_of_mem hs]
      exact overlap_length a b s
    · have hslice : (fun x => (x,s)) ⁻¹' E = ∅ := by
        ext x
        simp [E, hs]
      rw [hslice, measure_empty, indicator_of_notMem hs]

end ReverseEntropy

namespace ReverseEntropy

theorem width_positive_of_scale {L t : ℝ} (hL : 1024 ≤ L) (ht : 1 ≤ t) :
    0 < width L t := by
  have hp : 0 < L := by linarith
  have ht' : 0 < t := by linarith
  have hc : 0 ≤ (L^2-1)*S := mul_nonneg (by nlinarith) (by linarith [one_le_S])
  exact lt_min (by positivity) (by positivity)

def projectedKernel (L : ℝ) (i : Axis) (t s : ℝ) : ENNReal :=
  ENNReal.ofReal (sectionWeight L t) * ENNReal.ofReal (boxProfile i (width L t) t s)

theorem projectedKernel_measurable (L : ℝ) (i : Axis) :
    Measurable (Function.uncurry (projectedKernel L i)) := by
  have hw : Measurable (fun t => sectionWeight L t) := by unfold sectionWeight; fun_prop
  have hm : Measurable (fun z : ℝ × ℝ => (width L z.1,z.1,z.2)) := by unfold width; fun_prop
  exact (hw.comp measurable_fst).ennreal_ofReal.mul
    ((boxProfile_measurable i).comp hm).ennreal_ofReal

def rawProfile (L : ℝ) (i : Axis) (J : Set ℝ) (s : ℝ) : ENNReal :=
  ∫⁻ t in J, projectedKernel L i t s

theorem rawProfile_measurable (L : ℝ) (i : Axis) (J : Set ℝ) :
    Measurable (rawProfile L i J) :=
  (projectedKernel_measurable L i).lintegral_prod_left

theorem beta_positive (L : ℝ) : 0 < beta L := by unfold beta delta; positivity

theorem sectionWeight_nonnegative (L : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ sectionWeight L t := mul_nonneg (beta_positive L).le (rpow_nonneg (by linarith) _)

theorem width_add_le {L t : ℝ} (hL : 1024 ≤ L) (ht : t ≤ T L) :
    width L t+t ≤ (L+1)*T L := calc
  _ ≤ L*t+t := add_le_add (show width L t ≤ L*t from min_le_left _ _) le_rfl
  _ = (L+1)*t := by ring
  _ ≤ _ := mul_le_mul_of_nonneg_left ht (by linarith)

theorem rawProfile_bound {L : ℝ} (hL : 1024 ≤ L) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsub : J ⊆ Icc 1 (T L)) (i : Axis) (s : ℝ) :
    rawProfile L i J s ≤
      (ENNReal.ofReal (beta L) * ENNReal.ofReal (2*((L+1)*T L))) *
        (volume : Measure ℝ) (Icc 1 (T L)) := by
  unfold rawProfile
  let B := ENNReal.ofReal (beta L) * ENNReal.ofReal (2*((L+1)*T L))
  have hle : (∫⁻ t in J, projectedKernel L i t s) ≤ ∫⁻ _ in J, B := by
    apply lintegral_mono_ae
    apply (ae_restrict_iff' hJ).mpr
    exact Filter.Eventually.of_forall fun t ht => by
      have h := hJsub ht
      have ht0 : 0 ≤ t := by linarith [h.1]
      have hp : t ^ (-beta L-1) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1) h.1
          (show -beta L-1 ≤ 0 by linarith [beta_positive L])
      have hs : sectionWeight L t ≤ beta L := by
        unfold sectionWeight
        simpa using mul_le_mul_of_nonneg_left hp (beta_positive L).le
      have hg := boxProfile_le i (width_positive_of_scale hL h.1).le ht0 s
      apply mul_le_mul' (ENNReal.ofReal_le_ofReal hs)
      exact ENNReal.ofReal_le_ofReal (hg.trans (by linarith [width_add_le hL h.2]))
  rw [lintegral_const, Measure.restrict_apply_univ] at hle
  exact hle.trans (mul_le_mul_right (measure_mono hJsub) _)

theorem rawProfile_finite {L : ℝ} (hL : 1024 ≤ L) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsub : J ⊆ Icc 1 (T L)) (i : Axis) (s : ℝ) :
    rawProfile L i J s ≠ ⊤ := by
  refine (lt_of_le_of_lt (rawProfile_bound hL hJ hJsub i s) ?_).ne
  rw [Real.volume_Icc]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top

theorem rawProfile_zero {L : ℝ} (hL : 1024 ≤ L) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsub : J ⊆ Icc 1 (T L)) (i : Axis) {s : ℝ}
    (hs : (L+1)*T L < |s|) : rawProfile L i J s = 0 := by
  unfold rawProfile
  rw [setLIntegral_congr_fun hJ (g := fun _ => 0), lintegral_zero]
  intro t ht
  have h := hJsub ht
  change projectedKernel L i t s = 0
  rw [projectedKernel, boxProfile_zero i (width_positive_of_scale hL h.1).le
    (by linarith [h.1]) ((width_add_le hL h.2).trans_lt hs), ENNReal.ofReal_zero, mul_zero]

theorem rawProfile_law (L : ℝ) (i : Axis) (J : Set ℝ)
    (hJ : MeasurableSet J) {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ s in A, rawProfile L i J s) =
      ∫⁻ t in J, ENNReal.ofReal (sectionWeight L t) *
        (volume : Measure (ℝ × ℝ)) (i.project ⁻¹' A ∩ box (width L t) t) := by
  unfold rawProfile
  have hm : Measurable (Function.uncurry (fun s t => projectedKernel L i t s)) :=
    (projectedKernel_measurable L i).comp measurable_swap
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply setLIntegral_congr_fun hJ
  intro t ht
  dsimp only [projectedKernel]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, boxProjection_volume i (width L t) t hA]

theorem rawProfile_total {L : ℝ} (hL : 1024 ≤ L) (i : Axis) {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ T L) :
    (∫⁻ s, rawProfile L i (Ioc a b) s) =
      ENNReal.ofReal (4 * beta L * ∫ t in a..b, scaleWeight L t) := by
  have hJ : Ioc a b ⊆ Icc 1 (T L) := fun _ hx => ⟨ha.trans hx.1.le,hx.2.trans hb⟩
  rw [← setLIntegral_univ, rawProfile_law L i _ measurableSet_Ioc MeasurableSet.univ]
  calc
    _ = ∫⁻ t in Ioc a b, ENNReal.ofReal (4*beta L*scaleWeight L t) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have h1 := (hJ ht).1
      have hbox : box (width L t) t = {z | potential L z ≤ t} := by
        ext z
        simp only [box, Set.mem_ofPred_eq, sublevel_rect L t (by linarith) h1, abs_le, Set.mem_prod, mem_Icc]
      dsimp only
      rw [preimage_univ, univ_inter, hbox, rectangle_volume hL h1,
        ← ENNReal.ofReal_mul (sectionWeight_nonnegative L h1)]
      congr 1
      unfold sectionWeight scaleWeight
      have hp : 0 < t := by linarith
      rw [show -beta L-1 = -1 + -beta L by ring, Real.rpow_add hp, Real.rpow_neg_one]
      field_simp [hp.ne']
    _ = _ := by
      have hc : ContinuousOn (fun t => 4*beta L*scaleWeight L t) (Icc a b) := by
        apply ContinuousOn.const_mul
        unfold scaleWeight
        apply ContinuousOn.mul
        · unfold width; fun_prop
        · intro t ht
          exact (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1]))).continuousWithinAt
      have hI : Integrable (fun t => 4*beta L*scaleWeight L t) (volume.restrict (Ioc a b)) :=
        hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] (fun t => 4*beta L*scaleWeight L t) := by
        apply (ae_restrict_iff' measurableSet_Ioc).mpr
        exact Filter.Eventually.of_forall fun t ht => by
          have h := hJ ht
          unfold scaleWeight
          exact mul_nonneg (by linarith [beta_positive L])
            (mul_nonneg (width_positive_of_scale hL h.1).le (rpow_nonneg (by linarith [h.1]) _))
      rw [← ofReal_integral_eq_lintegral_ofReal hI hn, intervalIntegral.integral_of_le hab, integral_const_mul]

end ReverseEntropy

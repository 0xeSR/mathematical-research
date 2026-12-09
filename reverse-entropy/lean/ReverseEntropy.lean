import ReverseEntropyProjections
import Mathlib.Tactic.FinCases

open Real Set MeasureTheory
open scoped BigOperators

noncomputable section
namespace ReverseEntropy

def rawMass (L : ℝ) : ℝ := ∫ z : ℝ × ℝ, rawDensity L z
def jointDensity (L : ℝ) (z : ℝ × ℝ) : ℝ := (rawMass L)⁻¹ * rawDensity L z
def jointLaw (L : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (jointDensity L z))

def rectangleLaw (L t : ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (4 * width L t * t))⁻¹ •
    volume.restrict {z | potential L z ≤ t}

/-- The proposed joint law is the continuous mixture of normalized rectangles. -/
theorem joint_rectangle_mixture {L : ℝ} (hL : 1024 ≤ L)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    jointLaw L A = ∫⁻ t in Icc 1 (T L), ENNReal.ofReal (scaleWeight L t / totalMass L) *
      rectangleLaw L t A := by
  have hp : 0 < L := by linarith
  have hb : 0 < beta L := by unfold beta delta; positivity
  have hm : 0 < totalMass L := (mass_probabilities hL).1
  have hz : rawMass L = 4 * beta L * totalMass L := rawMass_formula hL
  have hC : 0 < (rawMass L)⁻¹ := by rw [hz]; positivity
  obtain ⟨hS,hR,hT⟩ := scale_orders hL
  rw [jointLaw, withDensity_apply _ hA]
  simp only [jointDensity, ENNReal.ofReal_mul hC.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    raw_layer_measure (hS.trans (hR.trans hT)) A, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hc : 0 ≤ (L^2-1)*S := mul_nonneg (by nlinarith) (by linarith)
  have hw : 0 < width L t := lt_min (by positivity) (by positivity)
  have ha : 0 < 4 * width L t * t := by positivity
  have hsec : (rawMass L)⁻¹ * sectionWeight L t =
      (scaleWeight L t / totalMass L) / (4 * width L t * t) := by
    unfold sectionWeight scaleWeight
    rw [hz, show -beta L - 1 = -1 + -beta L by ring, Real.rpow_add ht0, Real.rpow_neg_one]
    field_simp
  dsimp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le, hsec, ENNReal.ofReal_div_of_pos ha,
    div_eq_mul_inv, mul_assoc]
  simp [rectangleLaw, Measure.restrict_apply hA]

theorem projection_rectangle_mixture {L : ℝ} (hL : 1024 ≤ L)
    (a b : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (jointLaw L).map (fun z => a*z.1+b*z.2) A =
      ∫⁻ t in Icc 1 (T L), ENNReal.ofReal (scaleWeight L t / totalMass L) *
        (rectangleLaw L t).map (fun z => a*z.1+b*z.2) A := by
  have hm : Measurable (fun z : ℝ × ℝ => a*z.1+b*z.2) := by fun_prop
  simp_rw [Measure.map_apply hm hA]
  exact joint_rectangle_mixture hL (hm hA)

/-- The centered-interval comparisons for one rectangular component. -/
theorem rectangular_projection_peaking {L t : ℝ} (hL : 1024 ≤ L) (ht : 1 ≤ t) (r : ℝ) :
    (rectangleLaw L t).map (fun z => z.1+z.2) (Icc (-r) r) ≤
      (rectangleLaw L t).map Prod.fst (Icc (-r) r) ∧
    (rectangleLaw L t).map (fun z => z.1+z.2) (Icc (-r) r) ≤
      (rectangleLaw L t).map Prod.snd (Icc (-r) r) := by
  have hp : 0 < L := by linarith
  have hm : Measurable (fun z : ℝ × ℝ => z.1+z.2) := by fun_prop
  have hbox : {z | potential L z ≤ t} = Icc (-(width L t)) (width L t) ×ˢ Icc (-t) t := by
    ext z
    simp only [Set.mem_ofPred_eq, sublevel_rect L t hp ht, abs_le, Set.mem_prod, Set.mem_Icc]
  rw [Measure.map_apply hm measurableSet_Icc, Measure.map_apply measurable_fst measurableSet_Icc,
    Measure.map_apply measurable_snd measurableSet_Icc]
  simp only [rectangleLaw, Measure.smul_apply, smul_eq_mul, hbox,
    Measure.restrict_apply (hm measurableSet_Icc),
    Measure.restrict_apply (measurable_fst measurableSet_Icc),
    Measure.restrict_apply (measurable_snd measurableSet_Icc)]
  exact ⟨mul_le_mul_right (rectangle_diagonal_le_first (width L t) t r) _,
    mul_le_mul_right (rectangle_diagonal_le_second (width L t) t r) _⟩

/-- The two centered-interval inequalities survive averaging over any
measurable subset of the scale interval with nonnegative weights. -/
theorem averaged_projection_peaking {L : ℝ} (hL : 1024 ≤ L) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsub : J ⊆ Icc 1 (T L)) (w : ℝ → ENNReal) (r : ℝ) :
    (∫⁻ t in J, w t * (rectangleLaw L t).map (fun z => z.1+z.2) (Icc (-r) r)) ≤
      (∫⁻ t in J, w t * (rectangleLaw L t).map Prod.fst (Icc (-r) r)) ∧
    (∫⁻ t in J, w t * (rectangleLaw L t).map (fun z => z.1+z.2) (Icc (-r) r)) ≤
      (∫⁻ t in J, w t * (rectangleLaw L t).map Prod.snd (Icc (-r) r)) := by
  constructor <;> apply lintegral_mono_ae <;> apply (ae_restrict_iff' hJ).mpr
  · exact Filter.Eventually.of_forall fun t ht =>
      mul_le_mul_right (rectangular_projection_peaking hL (hJsub ht).1 r).1 _
  · exact Filter.Eventually.of_forall fun t ht =>
      mul_le_mul_right (rectangular_projection_peaking hL (hJsub ht).1 r).2 _

theorem normalized_density {L : ℝ} (hL : 1024 ≤ L) :
    0 < rawMass L ∧ Integrable (jointDensity L) ∧
    (∫ z, jointDensity L z) = 1 ∧ HasCompactSupport (jointDensity L) ∧
    (∀ z, 0 ≤ jointDensity L z ∧ jointDensity L (-z) = jointDensity L z) := by
  have hLp : 0 < L := by linarith
  have hS : 1 < S := by unfold S; exact one_lt_exp_iff.mpr (by norm_num)
  have ho := scale_orders hL
  have hT : 1 < T L := hS.trans_le (ho.2.1.trans ho.2.2)
  have hcomp := compact_rawDensity hLp hT.le
  have hcont := continuous_rawDensity L
  have hI : Integrable (rawDensity L) := hcont.integrable_of_hasCompactSupport hcomp
  have hz : 0 < rawDensity L (0,0) := by
    apply (raw_positive_iff (by linarith) _).mpr
    have hcoef : 0 ≤ (L^2-1)*S := by
      exact mul_nonneg (by nlinarith) (by linarith [one_le_S])
    simp [potential]
    exact ⟨hT, by linarith, by linarith⟩
  have hm : 0 < rawMass L :=
    integral_pos_of_integrable_nonneg_nonzero hcont hI (fun _ => le_max_right _ _) hz.ne'
  refine ⟨hm, hI.const_mul _, ?_, ?_, ?_⟩
  · unfold jointDensity
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  · exact HasCompactSupport.mul_left (f := fun _ => (rawMass L)⁻¹) hcomp
  · intro z
    exact ⟨mul_nonneg (inv_nonneg.mpr hm.le) (le_max_right _ _),
      congrArg ((rawMass L)⁻¹ * ·) (density_even L z)⟩

theorem joint_probability {L : ℝ} (hL : 1024 ≤ L) : IsProbabilityMeasure (jointLaw L) := by
  obtain ⟨_, hi, he, _, hp⟩ := normalized_density hL
  have hnn : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ))] jointDensity L :=
    Filter.Eventually.of_forall (fun z => (hp z).1)
  constructor
  unfold jointLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := integral_eq_lintegral_of_nonneg_ae hnn hi.aestronglyMeasurable
  rw [he] at h
  apply ENNReal.toReal_eq_toReal_iff' (hi.lintegral_lt_top.ne) ENNReal.one_ne_top |>.mp
  simpa using h.symm

def regimeProbability (L : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then innerMass L / totalMass L
  else if i = 1 then transitionMass L / totalMass L
  else outerMass L / totalMass L

theorem regime_weights {L : ℝ} (hL : 1024 ≤ L) :
    (∀ j, 0 ≤ regimeProbability L j) ∧
    (∑ j, regimeProbability L j) = 1 ∧
    (1/3:ℝ) < regimeProbability L 0 ∧ (1/3:ℝ) < regimeProbability L 2 := by
  obtain ⟨hp, hi, ho⟩ := mass_probabilities hL
  have ht := transition_bounds hL
  refine ⟨?_, ?_, by simpa [regimeProbability] using hi, by simpa [regimeProbability] using ho⟩
  · intro j
    fin_cases j
    · have := hi.le
      simp [regimeProbability]
      linarith
    · simpa [regimeProbability] using div_nonneg ht.1 hp.le
    · have := ho.le
      simp [regimeProbability]
      linarith
  · rw [Fin.sum_univ_three]
    norm_num [regimeProbability, Fin.ext_iff]
    rw [← add_div, ← add_div, ← total_mass_eq hL, div_self hp.ne']

def AreProjections (L : ℝ) (X Y D : ShannonDensity) : Prop :=
  X.law = (jointLaw L).map Prod.fst ∧
  Y.law = (jointLaw L).map Prod.snd ∧
  D.law = (jointLaw L).map (fun z => z.1 + z.2)

/-- The distributional bridge and within-regime comparisons from the note. -/
def ProjectionFacts (L : ℝ) : Prop :=
  ∃ (X Y D : ShannonDensity) (x y d : Fin 3 → ShannonDensity),
    AreProjections L X Y D ∧
    mixes (regimeProbability L) x X ∧ mixes (regimeProbability L) y Y ∧
    mixes (regimeProbability L) d D ∧
    (∀ j, h (x j) ≤ h (d j)) ∧ (∀ j, h (y j) ≤ h (d j)) ∧
    log (L/2) ≤ h (d 2) - h (x 2) ∧ log L ≤ h (d 0) - h (y 0)

def BoundedSymmetricUnimodal (f : ShannonDensity) : Prop :=
  Measurable f.density ∧ (∀ x, f.density |x| = f.density x) ∧
  AntitoneOn f.density (Ici 0) ∧ ∃ B : ℝ, ∀ x, f.density x ≤ B

def BoundedSupport (f : ShannonDensity) : Prop :=
  ∃ A : ℝ, ∀ x ∉ Icc (-A) A, f.density x = 0

private theorem entropy_of_peaking {u w : ShannonDensity}
    (hu : BoundedSupport u) (hw : BoundedSymmetricUnimodal w) (hp : MorePeaked u w) : h u ≤ h w := by
  obtain ⟨_, ha⟩ := hu
  obtain ⟨hm, he, hi, _, hb⟩ := hw
  exact peakedness_orders_entropy hp hm he hi ha hb

/-- It suffices to verify the stated projection laws, mixture identities,
and centered-interval comparisons. The entropy comparisons then follow. -/
theorem projectionFacts_of_peaking {L : ℝ} (hL : 1024 ≤ L)
    {X Y D : ShannonDensity} {x y d : Fin 3 → ShannonDensity}
    (hproj : AreProjections L X Y D)
    (hX : mixes (regimeProbability L) x X) (hY : mixes (regimeProbability L) y Y)
    (hD : mixes (regimeProbability L) d D)
    (hxb : ∀ j, BoundedSupport (x j)) (hyb : ∀ j, BoundedSupport (y j))
    (hdu : ∀ j, BoundedSymmetricUnimodal (d j))
    (hxp : ∀ j, MorePeaked (x j) (d j)) (hyp : ∀ j, MorePeaked (y j) (d j))
    (hinner : x 0 = scale (y 0) L (by linarith))
    (houter : MorePeaked (x 2) (scale (y 2) (2/L) (by positivity)))
    (hou : BoundedSymmetricUnimodal (scale (y 2) (2/L) (by positivity))) : ProjectionFacts L := by
  have hx j := entropy_of_peaking (hxb j) (hdu j) (hxp j)
  have hy j := entropy_of_peaking (hyb j) (hdu j) (hyp j)
  have hout := entropy_of_peaking (hxb 2) hou houter
  rw [h_scale, Real.log_div (by norm_num : (2:ℝ) ≠ 0) (by linarith : L ≠ 0)] at hout
  have hide := hx 0
  rw [hinner, h_scale] at hide
  refine ⟨X,Y,D,x,y,d,hproj,hX,hY,hD,hx,hy,?_,by linarith⟩
  rw [Real.log_div (by linarith : L ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  linarith [hy 2]


def regimeLeft (L : ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then 1 else if j = 1 then S else R L

def regimeRight (L : ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then S else if j = 1 then R L else T L

abbrev regimeSet (L : ℝ) (j : Fin 3) : Set ℝ :=
  Ioc (regimeLeft L j) (regimeRight L j)

abbrev regimeNormalizer (L : ℝ) (j : Fin 3) : ℝ :=
  4 * beta L * ∫ t in regimeLeft L j..regimeRight L j, scaleWeight L t

private theorem strict_scale_orders {L : ℝ} (hL : 1024 ≤ L) :
    1 < S ∧ S < R L ∧ R L < T L := by
  have hs : 0 < S := by unfold S; positivity
  have hSq : 1 < L^2 := by nlinarith
  have hr : 0 < R L := by unfold R; positivity
  refine ⟨by unfold S; exact one_lt_exp_iff.mpr (by norm_num),
    by unfold R; nlinarith [mul_pos (sub_pos.mpr hSq) hs], ?_⟩
  unfold T
  nth_rw 1 [← mul_one (R L)]
  exact mul_lt_mul_of_pos_left (one_lt_exp_iff.mpr (by unfold delta; positivity)) hr

private theorem regime_endpoints {L : ℝ} (hL : 1024 ≤ L) (j : Fin 3) :
    1 ≤ regimeLeft L j ∧ regimeLeft L j < regimeRight L j ∧ regimeRight L j ≤ T L := by
  obtain ⟨hs,hr,ht⟩ := strict_scale_orders hL
  fin_cases j <;> simp [regimeLeft, regimeRight, Fin.ext_iff] <;> grind

private theorem regime_subset {L : ℝ} (hL : 1024 ≤ L) (j : Fin 3) :
    regimeSet L j ⊆ Icc 1 (T L) := fun _ hx =>
  ⟨(regime_endpoints hL j).1.trans hx.1.le, hx.2.trans (regime_endpoints hL j).2.2⟩

private theorem regimeNormalizer_positive {L : ℝ} (hL : 1024 ≤ L) (j : Fin 3) :
    0 < regimeNormalizer L j := by
  obtain ⟨ha,hab,_⟩ := regime_endpoints hL j
  have hc : ContinuousOn (scaleWeight L) (Icc (regimeLeft L j) (regimeRight L j)) := by
    unfold scaleWeight
    apply ContinuousOn.mul
    · unfold width; fun_prop
    · intro t ht
      exact (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hp (t : ℝ) (ht : regimeLeft L j ≤ t) : 0 < scaleWeight L t := by
    unfold scaleWeight
    exact mul_pos (width_positive_of_scale hL (ha.trans ht))
      (Real.rpow_pos_of_pos (by linarith) _)
  exact mul_pos (mul_pos (by norm_num) (beta_positive L))
    (intervalIntegral.integral_pos hab hc (fun t ht => (hp t ht.1.le).le)
      ⟨_,⟨le_rfl,hab.le⟩,hp _ le_rfl⟩)

def regimeProjection {L : ℝ} (hL : 1024 ≤ L) (i : Axis) (j : Fin 3) : ShannonDensity :=
  profileDensity hL i measurableSet_Ioc (regime_subset hL j) (regimeNormalizer_positive hL j)
    (let h := regime_endpoints hL j; rawProfile_total hL i h.1 h.2.1.le h.2.2)

private theorem full_subset (L : ℝ) : Ioc 1 (T L) ⊆ Icc 1 (T L) := Ioc_subset_Icc_self

def fullProjection {L : ℝ} (hL : 1024 ≤ L) (i : Axis) : ShannonDensity :=
  profileDensity hL i measurableSet_Ioc (full_subset L)
    (mul_pos (mul_pos (by norm_num) (beta_positive L)) (mass_probabilities hL).1)
    (let h := scale_orders hL; rawProfile_total hL i le_rfl (h.1.trans (h.2.1.trans h.2.2)) le_rfl)

private theorem fullProjection_law {L : ℝ} (hL : 1024 ≤ L) (i : Axis) :
    (fullProjection hL i).law = (jointLaw L).map i.project := by
  ext A hA
  rw [Measure.map_apply i.measurable_project hA, jointLaw, withDensity_apply _ (i.measurable_project hA)]
  have hM : 0 < rawMass L := (normalized_density hL).1
  have hT' := scale_orders hL
  have raw := raw_layer_measure (hT'.1.trans (hT'.2.1.trans hT'.2.2)) (i.project ⁻¹' A)
  simp only [jointDensity, ENNReal.ofReal_mul (inv_nonneg.mpr hM.le)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, raw]
  have hf : (fullProjection hL i).law A =
      (ENNReal.ofReal (4 * beta L * totalMass L))⁻¹ *
        ∫⁻ t in Ioc 1 (T L), ENNReal.ofReal (sectionWeight L t) *
          (volume : Measure (ℝ × ℝ)) (i.project ⁻¹' A ∩ box (width L t) t) :=
    profileDensity_law hL i measurableSet_Ioc (full_subset L) _ _ hA
  rw [hf, ← rawMass_formula hL, ENNReal.ofReal_inv_of_pos hM]
  congr 1
  have he : volume.restrict (Ioc 1 (T L)) = (volume : Measure ℝ).restrict (Icc 1 (T L)) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [he]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hbox : box (width L t) t = {z | potential L z ≤ t} := by
    ext z
    simp only [box, Set.mem_ofPred_eq, sublevel_rect L t (by linarith) ht.1, abs_le, Set.mem_prod, mem_Icc]
  dsimp only
  rw [hbox]

private theorem regimeNormalizer_weight {L : ℝ} (j : Fin 3) :
    regimeNormalizer L j / (4 * beta L * totalMass L) = regimeProbability L j := by
  have hb := (beta_positive L).ne'
  fin_cases j <;> simp [regimeNormalizer, regimeLeft, regimeRight, regimeProbability,
    Fin.ext_iff, innerMass, transitionMass, outerMass] <;> field_simp

private theorem rawProfile_partition {L : ℝ} (hL : 1024 ≤ L) (i : Axis) (s : ℝ) :
    rawProfile L i (Ioc 1 (T L)) s = ∑ j, rawProfile L i (regimeSet L j) s := by
  obtain ⟨hs,hr,ht⟩ := scale_orders hL
  have hd : Disjoint (Ioc 1 S ∪ Ioc S (R L)) (Ioc (R L) (T L)) := by
    rw [Ioc_union_Ioc_eq_Ioc hs hr]
    exact Ioc_disjoint_Ioc_of_le le_rfl
  simp only [Fin.sum_univ_three, regimeSet, regimeLeft, regimeRight, Fin.ext_iff]
  have he : Ioc 1 (T L) = (Ioc 1 S ∪ Ioc S (R L)) ∪ Ioc (R L) (T L) := by
    rw [Ioc_union_Ioc_eq_Ioc hs hr, Ioc_union_Ioc_eq_Ioc (hs.trans hr) ht]
  unfold rawProfile
  rw [he, lintegral_union measurableSet_Ioc hd, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  rfl

private theorem fullProjection_mixes {L : ℝ} (hL : 1024 ≤ L) (i : Axis) :
    mixes (regimeProbability L) (regimeProjection hL i) (fullProjection hL i) := by
  intro s
  change (rawProfile L i (Ioc 1 (T L)) s).toReal / (4 * beta L * totalMass L) =
    ∑ j, regimeProbability L j * ((rawProfile L i (regimeSet L j) s).toReal / regimeNormalizer L j)
  rw [rawProfile_partition hL i,
    ENNReal.toReal_sum (fun j _ => rawProfile_finite hL measurableSet_Ioc (regime_subset hL j) i s),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [← regimeNormalizer_weight j]
  have cancel (v m n : ℝ) (hn : n ≠ 0) (hm : m ≠ 0) :
      v/m = (n/m)*(v/n) := by field_simp
  exact cancel _ _ _ (regimeNormalizer_positive hL j).ne'
    (mul_pos (mul_pos (by norm_num) (beta_positive L)) (mass_probabilities hL).1).ne'

private theorem regimeProjection_diagonal_peakedness {L : ℝ} (hL : 1024 ≤ L) (j : Fin 3) :
    MorePeaked (regimeProjection hL .first j) (regimeProjection hL .diagonal j) ∧
    MorePeaked (regimeProjection hL .second j) (regimeProjection hL .diagonal j) := by
  constructor <;> intro r _ <;> unfold regimeProjection <;>
    rw [profileDensity_law _ _ _ _ _ _ measurableSet_Icc, profileDensity_law _ _ _ _ _ _ measurableSet_Icc] <;>
    apply mul_le_mul_right _ _ <;> apply lintegral_mono <;> intro t <;>
    apply mul_le_mul_right _ _
  · exact rectangle_diagonal_le_first (width L t) t r
  · exact rectangle_diagonal_le_second (width L t) t r

private theorem regimeProjection_support {L : ℝ} (hL : 1024 ≤ L) (i : Axis) (j : Fin 3) :
    BoundedSupport (regimeProjection hL i j) :=
  ⟨(L+1)*T L, fun _ hs => normalizedProfile_support hL i measurableSet_Ioc
    (regime_subset hL j) _ hs⟩

private theorem regimeDiagonal_unimodal {L : ℝ} (hL : 1024 ≤ L) (j : Fin 3) :
    BoundedSymmetricUnimodal (regimeProjection hL .diagonal j) := by
  refine ⟨normalizedProfile_measurable L .diagonal _ _, normalizedProfile_abs L _ _,
    normalizedProfile_antitone hL measurableSet_Ioc (regime_subset hL j)
      (regimeNormalizer_positive hL j), ?_⟩
  obtain ⟨B,hB⟩ := normalizedProfile_bounded hL .diagonal measurableSet_Ioc
    (regime_subset hL j) (regimeNormalizer_positive hL j)
  exact ⟨B,fun s => (hB s).2⟩

private theorem scale_centered_law (f : ShannonDensity) {c : ℝ} (hc : 0 < c)
    {r : ℝ} (hr : 0 ≤ r) :
    (scale f c hc).law (Icc (-r) r) = f.law (Icc (-(r/c)) (r/c)) := by
  have hr' : 0 ≤ r/c := div_nonneg hr hc.le
  let g := scale f c hc
  change g.law (Icc (-r) r) = f.law _
  simp only [ShannonDensity.law, withDensity_apply _ measurableSet_Icc]
  rw [← ofReal_integral_eq_lintegral_ofReal g.integrable.integrableOn
      (Filter.Eventually.of_forall g.nonnegative),
    ← ofReal_integral_eq_lintegral_ofReal f.integrable.integrableOn
      (Filter.Eventually.of_forall f.nonnegative)]
  congr 1
  change (∫ x in Icc (-r) r, c⁻¹ * f.density (c⁻¹*x)) = _
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    ← intervalIntegral.integral_of_le (by linarith : -(r/c) ≤ r/c),
    intervalIntegral.integral_comp_mul_left _ (inv_ne_zero hc.ne')]
  rw [inv_inv]
  simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  congr 1 <;> field_simp

private theorem scaled_unimodal {f : ShannonDensity} (hf : BoundedSymmetricUnimodal f)
    {c : ℝ} (hc : 0 < c) : BoundedSymmetricUnimodal (scale f c hc) := by
  obtain ⟨hm,ha,ht,B,hB⟩ := hf
  refine ⟨((hm.comp (by fun_prop : Measurable (fun x : ℝ => c⁻¹*x)))).const_mul _,
    ?_, ?_, ⟨c⁻¹*B,fun s => mul_le_mul_of_nonneg_left (hB _) (inv_nonneg.mpr hc.le)⟩⟩
  · intro s
    change c⁻¹ * f.density (c⁻¹*|s|) = c⁻¹ * f.density (c⁻¹*s)
    rw [← abs_of_nonneg (inv_nonneg.mpr hc.le), ← abs_mul, ha, abs_of_nonneg (inv_nonneg.mpr hc.le)]
  · intro s hs t ht' hst
    exact mul_le_mul_of_nonneg_left
      (ht (mul_nonneg (inv_nonneg.mpr hc.le) (mem_Ici.mp hs))
        (mul_nonneg (inv_nonneg.mpr hc.le) (mem_Ici.mp ht'))
        (mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hc.le))) (inv_nonneg.mpr hc.le)

private theorem regimeSecond_unimodal {L : ℝ} (hL : 1024 ≤ L) (j : Fin 3) :
    BoundedSymmetricUnimodal (regimeProjection hL .second j) := by
  refine ⟨normalizedProfile_measurable L .second _ _, ?_, ?_, ?_⟩
  · intro s
    change normalizedProfile L .second _ _ |s| = normalizedProfile L .second _ _ s
    simp only [normalizedProfile, rawProfile, projectedKernel, boxProfile, abs_abs]
  · intro s hs t ht hst
    change normalizedProfile L .second _ _ t ≤ normalizedProfile L .second _ _ s
    apply div_le_div_of_nonneg_right _ (regimeNormalizer_positive hL j).le
    apply ENNReal.toReal_mono (rawProfile_finite hL measurableSet_Ioc (regime_subset hL j) .second s)
    apply lintegral_mono_ae
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Filter.Eventually.of_forall fun q hq => by
      have hs0 := mem_Ici.mp hs
      have ht0 := mem_Ici.mp ht
      have hw := (width_positive_of_scale hL (regime_subset hL j hq).1).le
      simp only [projectedKernel, boxProfile, abs_of_nonneg hs0, abs_of_nonneg ht0]
      apply mul_le_mul_right _ _
      apply ENNReal.ofReal_le_ofReal
      split_ifs <;> linarith
  · obtain ⟨B,hB⟩ := normalizedProfile_bounded hL .second measurableSet_Ioc
      (regime_subset hL j) (regimeNormalizer_positive hL j)
    exact ⟨B,fun s => (hB s).2⟩

private theorem shannonDensity_ext {f g : ShannonDensity} (he : f.density = g.density) : f = g := by
  cases f
  cases g
  congr

private theorem regime_inner_scale {L : ℝ} (hL : 1024 ≤ L) :
    regimeProjection hL .first 0 = scale (regimeProjection hL .second 0) L (by linarith) := by
  have hp : 0 < L := by linarith
  have hraw (s : ℝ) : rawProfile L .first (regimeSet L 0) s =
      ENNReal.ofReal (L⁻¹) * rawProfile L .second (regimeSet L 0) (L⁻¹*s) := by
    unfold rawProfile
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hts : t ≤ S := by simpa [regimeSet, regimeRight] using ht.2
    have hw : width L t = L*t := by rw [width_piecewise _ _ (by linarith), if_pos hts]
    have he : |L⁻¹*s| ≤ t ↔ |s| ≤ L*t := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div, div_le_iff₀ hp, mul_comm t L]
    dsimp only [projectedKernel, boxProfile]
    simp only [hw,he]
    split_ifs
    · rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
      congr 2
      field_simp
    · simp
  have hd : ∀ s, (regimeProjection hL .first 0).density s =
      (scale (regimeProjection hL .second 0) L hp).density s := by
    intro s
    change (rawProfile L .first (regimeSet L 0) s).toReal / regimeNormalizer L 0 =
      L⁻¹ * ((rawProfile L .second (regimeSet L 0) (L⁻¹*s)).toReal / regimeNormalizer L 0)
    rw [hraw, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le)]
    ring
  apply shannonDensity_ext
  exact funext hd

private theorem coordinate_box_volume (a b r : ℝ) :
    ((volume : Measure (ℝ × ℝ)) (Axis.first.project ⁻¹' Icc (-r) r ∩ box a b) =
      ENNReal.ofReal (2*min a r) * ENNReal.ofReal (2*b)) ∧
    ((volume : Measure (ℝ × ℝ)) (Axis.second.project ⁻¹' Icc (-r) r ∩ box a b) =
      ENNReal.ofReal (2*a) * ENNReal.ofReal (2*min b r)) := by
  have hi (u : ℝ) : Icc (-r) r ∩ Icc (-u) u = Icc (-(min u r)) (min u r) := by
    ext s
    simp only [mem_inter_iff, mem_Icc]
    rw [← abs_le, ← abs_le, ← abs_le, le_min_iff, and_comm]
  constructor
  · have he : Axis.first.project ⁻¹' Icc (-r) r ∩ box a b =
        (Icc (-r) r ∩ Icc (-a) a) ×ˢ Icc (-b) b := by
      ext z
      simp only [box, Axis.project, mem_inter_iff, mem_preimage, mem_prod, and_assoc]
    rw [he, hi, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    congr 2 <;> ring
  · have he : Axis.second.project ⁻¹' Icc (-r) r ∩ box a b =
        Icc (-a) a ×ˢ (Icc (-r) r ∩ Icc (-b) b) := by
      ext z
      simp only [box, Axis.project, mem_inter_iff, mem_preimage, mem_prod, and_left_comm]
    rw [he, hi, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    congr 2 <;> ring

private theorem outer_box_comparison {a b c r : ℝ} (ha : 0 ≤ a)
    (hc : 0 < c) (hr : 0 ≤ r) (hw : a ≤ c*b) :
    (volume : Measure (ℝ × ℝ)) (Axis.second.project ⁻¹' Icc (-(r/c)) (r/c) ∩ box a b) ≤
      volume (Axis.first.project ⁻¹' Icc (-r) r ∩ box a b) := by
  rw [(coordinate_box_volume a b (r/c)).2, (coordinate_box_volume a b r).1,
    ← ENNReal.ofReal_mul (show 0 ≤ 2*a by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ 2*min a r by positivity)]
  apply ENNReal.ofReal_le_ofReal
  by_cases h : a ≤ r
  · rw [min_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left b (r/c)) ha]
  · rw [min_eq_right (le_of_not_ge h)]
    have hrc : r/c*c = r := div_mul_cancel₀ _ hc.ne'
    have h₁ := mul_le_mul_of_nonneg_left (min_le_right b (r/c)) ha
    have h₂ := mul_le_mul_of_nonneg_right hw (div_nonneg hr hc.le)
    nlinarith [mul_assoc c b (r/c), mul_left_comm c b (r/c), congrArg (fun x => b*x) hrc]

private theorem regime_outer_peaked {L : ℝ} (hL : 1024 ≤ L) :
    MorePeaked (regimeProjection hL .first 2)
      (scale (regimeProjection hL .second 2) (2/L) (by positivity)) := by
  have hp : 0 < L := by linarith
  have hc : 0 < 2/L := by positivity
  intro r hr
  rw [scale_centered_law _ hc hr]
  unfold regimeProjection
  rw [profileDensity_law _ _ _ _ _ _ measurableSet_Icc, profileDensity_law _ _ _ _ _ _ measurableSet_Icc]
  apply mul_le_mul_right _ _
  apply lintegral_mono_ae
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  exact Filter.Eventually.of_forall fun t ht => by
    have hrt : R L ≤ t := by
      have := ht.1
      change regimeLeft L 2 < t at this
      simp [regimeLeft, Fin.ext_iff] at this
      exact this.le
    have ht1 := (regime_subset hL (2:Fin 3) ht).1
    have hs : 0 ≤ S := by linarith [one_le_S]
    have hw : width L t ≤ (2/L)*t := by
      apply (min_le_right _ _).trans
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hp.le
      unfold R at hrt
      linarith
    exact mul_le_mul_right (outer_box_comparison (width_positive_of_scale hL ht1).le
      hc hr hw) _

/-- All the density and regime hypotheses of the Shannon comparison hold for the explicit law. -/
theorem projectionFacts {L : ℝ} (hL : 1024 ≤ L) : ProjectionFacts L := by
  apply projectionFacts_of_peaking hL
    (X := fullProjection hL .first) (Y := fullProjection hL .second)
    (D := fullProjection hL .diagonal)
    (x := regimeProjection hL .first) (y := regimeProjection hL .second)
    (d := regimeProjection hL .diagonal)
  · exact ⟨fullProjection_law hL .first, fullProjection_law hL .second, fullProjection_law hL .diagonal⟩
  · exact fullProjection_mixes hL .first
  · exact fullProjection_mixes hL .second
  · exact fullProjection_mixes hL .diagonal
  · exact regimeProjection_support hL .first
  · exact regimeProjection_support hL .second
  · exact regimeDiagonal_unimodal hL
  · exact fun j => (regimeProjection_diagonal_peakedness hL j).1
  · exact fun j => (regimeProjection_diagonal_peakedness hL j).2
  · exact regime_inner_scale hL
  · exact regime_outer_peaked hL
  · exact scaled_unimodal (regimeSecond_unimodal hL 2) (by positivity)

theorem ratio_for_constructed_law {L : ℝ} (hL : 1024 ≤ L) (hf : ProjectionFacts L) :
    ∃ X Y D : ShannonDensity, AreProjections L X Y D ∧
      (L/2) ^ (1/3:ℝ) / 6 < exp (h D) / (exp (h X) + exp (h Y)) := by
  obtain ⟨X,Y,D,x,y,d,hp,hX,hY,hD,hx,hy,hxo,hyi⟩ := hf
  obtain ⟨h₁,h₂,hi,ho⟩ := regime_weights hL
  exact ⟨X,Y,D,hp,ratio_from_regime_comparisons hL h₁ h₂ hi ho hX hY hD hx hy hxo hyi⟩

theorem ratio_at_1024 (hf : ProjectionFacts 1024) :
    ∃ X Y D : ShannonDensity, AreProjections 1024 X Y D ∧
      4/3 < exp (h D) / (exp (h X) + exp (h Y)) := by
  obtain ⟨X,Y,D,hp,hq⟩ := ratio_for_constructed_law le_rfl hf
  exact ⟨X,Y,D,hp,bound_at_1024 ▸ hq⟩

theorem quantitative_violation (hf : ∀ L : ℝ, 1024 ≤ L → ProjectionFacts L)
    (M : ℝ) (hM : 0 < M) :
    ∃ L : ℝ, 1024 ≤ L ∧ ∃ X Y D : ShannonDensity, AreProjections L X Y D ∧
      M * (exp (h X) + exp (h Y)) < exp (h D) := by
  obtain ⟨L,hL,hle⟩ := unbounded_quantitative_bound M hM
  obtain ⟨X,Y,D,hp,hq⟩ := ratio_for_constructed_law hL (hf L hL)
  exact ⟨L,hL,X,Y,D,hp,(lt_div_iff₀ (by positivity)).mp (hle.trans_lt hq)⟩


/-- The constructed joint law has an unconditional, quantitative Shannon violation. -/
theorem shannon_gap {L : ℝ} (hL : 1024 ≤ L) :
    ∃ X Y D : ShannonDensity, AreProjections L X Y D ∧
      (L/2) ^ (1/3:ℝ) / 6 < exp (h D) / (exp (h X) + exp (h Y)) :=
  ratio_for_constructed_law hL (projectionFacts hL)

theorem shannon_gap_at_1024 :
    ∃ X Y D : ShannonDensity, AreProjections 1024 X Y D ∧
      4/3 < exp (h D) / (exp (h X) + exp (h Y)) :=
  ratio_at_1024 (projectionFacts le_rfl)

theorem shannon_gap_unbounded (M : ℝ) (hM : 0 < M) :
    ∃ L : ℝ, 1024 ≤ L ∧ ∃ X Y D : ShannonDensity, AreProjections L X Y D ∧
      M * (exp (h X) + exp (h Y)) < exp (h D) :=
  quantitative_violation (fun _ => projectionFacts) M hM

theorem density_concavity_parameter (L : ℝ) (hL : 1024 ≤ L) :
    let s : ℝ := -1/beta L;
    (-1/2 : ℝ) < s ∧ s < 0 ∧ s/(1+2*s) = -100*L^2 ∧
      ConvexOn ℝ {z | 0 < jointDensity L z} (fun z => jointDensity L z ^ s) := by
  have hLp : 0 < L := by linarith
  have hd : 0 < delta L := by unfold delta; positivity
  have hb : 2 < beta L := by unfold beta; linarith
  have hbp : 0 < beta L := by linarith
  have hT : 0 < T L := by
    obtain ⟨h1,h2,h3⟩ := scale_orders hL
    linarith [h1.trans (h2.trans h3)]
  have hm := (normalized_density hL).1
  dsimp only
  refine ⟨(lt_div_iff₀ hbp).mpr (by linarith), div_neg_of_neg_of_pos (by norm_num) hbp, ?_,
    negative_power_convex hLp hT (inv_pos.mpr hm)⟩
  have hden : 1 + 2 * (-1 / beta L) ≠ 0 := by
    have he : 1 + 2 * (-1 / beta L) = (beta L - 2) / beta L := by
      field_simp
      ring
    rw [he]
    exact (div_pos (by linarith) hbp).ne'
  apply (div_eq_iff hden).mpr
  unfold beta delta
  field_simp
  ring

def NegativeKappaConcave (κ : ℝ) (μ : Measure (ℝ × ℝ)) : Prop :=
  κ < 0 ∧ ∀ A B : Set (ℝ × ℝ), IsCompact A → IsCompact B →
    0 < μ.real A → 0 < μ.real B → ∀ t : ℝ, 0 < t → t < 1 →
      let K := Set.image2 (fun a b => (1-t) • a + t • b) A B
      0 < μ.real K ∧ (μ.real K)^κ ≤ (1-t)*(μ.real A)^κ + t*(μ.real B)^κ

/-- The direction of Borell's characterization used in the note. -/
def BorellInPlane : Prop :=
  ∀ s : ℝ, (-1/2 : ℝ) < s → s < 0 → ∀ f : (ℝ × ℝ) → ℝ,
    Measurable f → (∀ x, 0 ≤ f x) → Integrable f → (∫ x, f x) = 1 →
    ConvexOn ℝ {x | 0 < f x} (fun x => f x ^ s) →
    NegativeKappaConcave (s/(1+2*s)) (volume.withDensity fun x => ENNReal.ofReal (f x))

theorem joint_negative_kappa (hb : BorellInPlane) {L : ℝ} (hL : 1024 ≤ L) :
    NegativeKappaConcave (-100*L^2) (jointLaw L) := by
  obtain ⟨_, hi, hmass, _, hn⟩ := normalized_density hL
  obtain ⟨hs, hs0, hk, hc⟩ := density_concavity_parameter L hL
  have hm : Measurable (jointDensity L) :=
    ((continuous_rawDensity L).const_mul _).measurable
  exact hk ▸ hb (-1/beta L) hs hs0 (jointDensity L) hm (fun z => (hn z).1) hi hmass hc

theorem conditional_counterexamples (hb : BorellInPlane)
    (hf : ∀ L : ℝ, 1024 ≤ L → ProjectionFacts L) (M : ℝ) (hM : 0 < M) :
    ∃ L : ℝ, 1024 ≤ L ∧ IsProbabilityMeasure (jointLaw L) ∧
      NegativeKappaConcave (-100*L^2) (jointLaw L) ∧
      HasCompactSupport (jointDensity L) ∧ (∀ z, jointDensity L (-z) = jointDensity L z) ∧
      ∃ X Y D : ShannonDensity, AreProjections L X Y D ∧
        M * (exp (h X) + exp (h Y)) < exp (h D) := by
  obtain ⟨L,hL,X,Y,D,hp,hq⟩ := quantitative_violation hf M hM
  obtain ⟨_, _, _, hcompact, hs⟩ := normalized_density hL
  exact ⟨L,hL,joint_probability hL,joint_negative_kappa hb hL,hcompact,fun z => (hs z).2,X,Y,D,hp,hq⟩

/-- Only Borell's classical implication is an external theorem hypothesis.
The joint law, marginal densities and unbounded entropy gap are constructed in Lean. -/
theorem shannon_counterexamples (hb : BorellInPlane) (M : ℝ) (hM : 0 < M) :
    ∃ L : ℝ, 1024 ≤ L ∧ IsProbabilityMeasure (jointLaw L) ∧
      NegativeKappaConcave (-100*L^2) (jointLaw L) ∧
      HasCompactSupport (jointDensity L) ∧ (∀ z, jointDensity L (-z) = jointDensity L z) ∧
      ∃ X Y D : ShannonDensity, AreProjections L X Y D ∧
        M * (exp (h X) + exp (h Y)) < exp (h D) :=
  conditional_counterexamples hb (fun _ => projectionFacts) M hM

end ReverseEntropy

#print axioms ReverseEntropy.sublevel_rect
#print axioms ReverseEntropy.convex_potential
#print axioms ReverseEntropy.layer_cake_identity
#print axioms ReverseEntropy.rawMass_formula
#print axioms ReverseEntropy.joint_rectangle_mixture
#print axioms ReverseEntropy.projection_rectangle_mixture
#print axioms ReverseEntropy.averaged_projection_peaking
#print axioms ReverseEntropy.centered_uniform_interval
#print axioms ReverseEntropy.normalized_density
#print axioms ReverseEntropy.joint_probability
#print axioms ReverseEntropy.density_concavity_parameter
#print axioms ReverseEntropy.mass_probabilities
#print axioms ReverseEntropy.mixture_bounds
#print axioms ReverseEntropy.peakedness_orders_entropy
#print axioms ReverseEntropy.h_scale
#print axioms ReverseEntropy.projectionFacts_of_peaking
#print axioms ReverseEntropy.ratio_at_1024
#print axioms ReverseEntropy.quantitative_violation
#print axioms ReverseEntropy.conditional_counterexamples
#print axioms ReverseEntropy.boxProjection_volume
#print axioms ReverseEntropy.rawProfile_total
#print axioms ReverseEntropy.profileDensity_law
#print axioms ReverseEntropy.projectionFacts
#print axioms ReverseEntropy.shannon_gap
#print axioms ReverseEntropy.shannon_gap_at_1024
#print axioms ReverseEntropy.shannon_gap_unbounded
#print axioms ReverseEntropy.shannon_counterexamples

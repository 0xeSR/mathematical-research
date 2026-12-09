import ReverseEntropyGeometry

open Real Set MeasureTheory

noncomputable section
namespace ReverseEntropy

private theorem convex_negative_power {p : ℝ} (hp : p ≤ 0) :
    ConvexOn ℝ (Ioi 0) (fun t : ℝ => t ^ p) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := (convex_Ioi (0:ℝ)) hx hy ha hb hab
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have hmul := mul_le_mul_of_nonpos_right hlog hp
  simp only [smul_eq_mul, add_mul, mul_assoc] at hmul
  change (a*x+b*y)^p ≤ a*x^p + b*y^p
  rw [rpow_def_of_pos (show 0 < a*x+b*y from hxy),
    rpow_def_of_pos (show 0 < x from hx), rpow_def_of_pos (show 0 < y from hy)]
  exact (exp_le_exp.mpr hmul).trans
    (convexOn_exp.2 (mem_univ (log x*p)) (mem_univ (log y*p)) ha hb hab)

def cutoffFactor (b T t : ℝ) : ℝ := 1 - (t/T)^b

private theorem cutoff_pos {b T t : ℝ} (hb : 0 < b) (hT : 0 < T) (ht : t ∈ Ioo 0 T) :
    0 < cutoffFactor b T t := by
  unfold cutoffFactor
  have h := Real.rpow_lt_rpow (div_nonneg ht.1.le hT.le)
    ((div_lt_one hT).mpr ht.2) hb
  exact sub_pos.mpr (by simpa using h)

private theorem cutoff_antitone {b T : ℝ} (hb : 0 ≤ b) (hT : 0 < T) :
    AntitoneOn (cutoffFactor b T) (Ioo 0 T) := by
  intro x hx y _ hxy
  unfold cutoffFactor
  apply sub_le_sub_left
  exact rpow_le_rpow (div_nonneg hx.1.le hT.le) (div_le_div_of_nonneg_right hxy hT.le) hb

private theorem cutoff_concave {b T : ℝ} (hb : 1 ≤ b) (hT : 0 < T) :
    ConcaveOn ℝ (Ioo 0 T) (cutoffFactor b T) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy a c ha hc hsum
  have h := (convexOn_rpow hb).2
    (show x/T ∈ Ici (0:ℝ) from div_nonneg hx.1.le hT.le)
    (show y/T ∈ Ici (0:ℝ) from div_nonneg hy.1.le hT.le) ha hc hsum
  simp only [smul_eq_mul] at h ⊢
  rw [show a*(x/T)+c*(y/T) = (a*x+c*y)/T by ring] at h
  unfold cutoffFactor
  linarith

def cutoffInverse (b T t : ℝ) : ℝ := cutoffFactor b T t ^ (-1/b)

private theorem cutoffInverse_mono {b T : ℝ} (hb : 1 ≤ b) (hT : 0 < T) :
    MonotoneOn (cutoffInverse b T) (Ioo 0 T) := by
  intro x hx y hy hxy
  have hp : 0 < b := by linarith
  exact rpow_le_rpow_of_nonpos (cutoff_pos hp hT hy)
    (cutoff_antitone (by linarith) hT hx hy hxy) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le)

private theorem cutoffInverse_convex {b T : ℝ} (hb : 1 ≤ b) (hT : 0 < T) :
    ConvexOn ℝ (Ioo 0 T) (cutoffInverse b T) := by
  have hp : 0 < b := by linarith
  have hq : -1/b ≤ (0:ℝ) := div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy a c ha hc hsum
  have hc' := cutoff_concave hb hT
  have hxy := hc'.1 hx hy ha hc hsum
  have hz := hc'.2 hx hy ha hc hsum
  have hx' := cutoff_pos hp hT hx
  have hy' := cutoff_pos hp hT hy
  have h1 : 0 < a * cutoffFactor b T x + c * cutoffFactor b T y := by
    rcases ha.eq_or_lt with he | he
    · have hc0 : 0 < c := by linarith
      have he' : a = 0 := he.symm
      simp only [he',zero_mul,zero_add]
      exact mul_pos hc0 hy'
    · exact add_pos_of_pos_of_nonneg (mul_pos he hx') (mul_nonneg hc hy'.le)
  simp only [cutoffInverse, smul_eq_mul] at hz ⊢
  exact (rpow_le_rpow_of_nonpos h1 hz hq).trans
    ((convex_negative_power hq).2 hx' hy' ha hc hsum)

def cutoffGauge (b T t : ℝ) : ℝ := t * cutoffInverse b T t

theorem cutoffGauge_convex {b T : ℝ} (hb : 1 ≤ b) (hT : 0 < T) :
    ConvexOn ℝ (Ioo 0 T) (cutoffGauge b T) := by
  have hp : 0 < b := by linarith
  apply (convexOn_id (convex_Ioo (0:ℝ) T)).mul
    (cutoffInverse_convex hb hT) (fun x hx => hx.1.le)
  · intro x hx
    exact rpow_nonneg (cutoff_pos hp hT hx).le _
  · intro x hx y hy hxy
    exact not_lt.mp (fun h => (not_le_of_gt hxy) (cutoffInverse_mono hb hT hy hx h.le))

theorem cutoffGauge_mono {b T : ℝ} (hb : 1 ≤ b) (hT : 0 < T) :
    MonotoneOn (cutoffGauge b T) (Ioo 0 T) := by
  have hp : 0 < b := by linarith
  intro x hx y hy hxy
  exact mul_le_mul hxy (cutoffInverse_mono hb hT hx hy hxy)
    (rpow_nonneg (cutoff_pos hp hT hx).le _) hy.1.le

private theorem cutoff_identity {b T t : ℝ} (hb : 1 ≤ b) (hT : 0 < T) (ht : t ∈ Ioo 0 T) :
    (t^(-b) - T^(-b))^(-1/b) = cutoffGauge b T t := by
  have hp : 0 < b := by linarith
  have hfact : t^(-b) - T^(-b) = t^(-b) * cutoffFactor b T t := by
    unfold cutoffFactor
    rw [div_rpow ht.1.le hT.le, mul_sub, mul_one, ← mul_div_assoc,
      ← rpow_add ht.1, neg_add_cancel, rpow_zero, one_div, rpow_neg hT.le]
  rw [hfact, mul_rpow (rpow_nonneg ht.1.le _) (cutoff_pos hp hT ht).le,
    ← rpow_mul ht.1.le, show -b * (-1/b) = 1 by field_simp, rpow_one]
  rfl

theorem raw_positive_iff {L : ℝ} (hT : 0 < T L) (z : ℝ × ℝ) :
    0 < rawDensity L z ↔ potential L z < T L := by
  have hpot : 0 < potential L z := by linarith [one_le_potential L z]
  have hb : 0 < beta L := by unfold beta delta; positivity
  unfold rawDensity
  constructor
  · intro h
    by_contra! h'
    have ha := rpow_le_rpow_of_nonpos hT h' (neg_nonpos.mpr hb.le)
    simp [max_eq_right (sub_nonpos.mpr ha)] at h
  · intro h
    rw [max_eq_left (sub_nonneg.mpr (rpow_lt_rpow_of_neg hpot h (neg_neg_of_pos hb)).le)]
    exact sub_pos.mpr (rpow_lt_rpow_of_neg hpot h (neg_neg_of_pos hb))

/-- Negative (s)-concavity in density form on the strictly positive support. -/
theorem negative_power_convex {L : ℝ} (hL : 0 < L) (hT : 0 < T L) {C : ℝ} (hC : 0 < C) :
    ConvexOn ℝ {z | 0 < C * rawDensity L z}
      (fun z => (C * rawDensity L z) ^ (-1/beta L)) := by
  let K := {z : ℝ × ℝ | potential L z < T L}
  have hK : {z | 0 < C * rawDensity L z} = K := by
    ext z
    exact (mul_pos_iff_of_pos_left hC).trans (raw_positive_iff hT z)
  have hV := convex_potential L hL
  have hcK : Convex ℝ K := by
    simpa [K] using hV.convex_lt (T L)
  have hV' := hV.subset (subset_univ K) hcK
  have hb : 1 ≤ beta L := by
    have hd : 0 ≤ delta L := by unfold delta; positivity
    unfold beta
    linarith
  have hmaps (z : ℝ × ℝ) (hz : z ∈ K) : potential L z ∈ Ioo 0 (T L) :=
    ⟨by linarith [one_le_potential L z], hz⟩
  have hc : ConvexOn ℝ K (cutoffGauge (beta L) (T L) ∘ potential L) := by
    refine ⟨hcK, ?_⟩
    intro x hx y hy a b ha hbb hab
    have hx' := hmaps x hx
    have hy' := hmaps y hy
    have hz := hmaps _ (hcK hx hy ha hbb hab)
    have hw := (convex_Ioo (0:ℝ) (T L)) hx' hy' ha hbb hab
    exact (cutoffGauge_mono hb hT hz hw (hV'.2 hx hy ha hbb hab)).trans
      ((cutoffGauge_convex hb hT).2 hx' hy' ha hbb hab)
  rw [hK]
  apply (hc.smul (rpow_nonneg hC.le (-1/beta L))).congr
  intro z hz
  have hp := hmaps z hz
  have hb0 : 0 < beta L := by linarith
  change C ^ (-1/beta L) * cutoffGauge (beta L) (T L) (potential L z) =
    (C * rawDensity L z) ^ (-1/beta L)
  rw [mul_rpow hC.le (show 0 ≤ rawDensity L z from le_max_right _ _)]
  unfold rawDensity
  rw [max_eq_left (sub_nonneg.mpr (rpow_lt_rpow_of_neg hp.1 hp.2 (neg_neg_of_pos hb0)).le),
    cutoff_identity hb hT hp]

theorem continuous_rawDensity (L : ℝ) : Continuous (rawDensity L) := by
  unfold rawDensity
  exact ((continuous_potential L).rpow_const (fun x => Or.inl
    (show potential L x ≠ 0 by linarith [one_le_potential L x])) |>.sub continuous_const).max continuous_const

theorem compact_rawDensity {L : ℝ} (hL : 0 < L) (hT : 1 ≤ T L) :
    HasCompactSupport (rawDensity L) := by
  let K := Icc (-(L*T L)) (L*T L) ×ˢ Icc (-(T L)) (T L)
  apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc : IsCompact K)
  intro z hz
  have hT' : 0 < T L := by linarith
  by_contra hn
  have hr : 0 < rawDensity L z := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hn)
  have hpot := (raw_positive_iff hT' z).mp hr
  have ⟨hx,hy⟩ := (sublevel_rect L (T L) hL hT z).mp hpot.le
  have hxt := hx.trans (min_le_left _ _)
  exact hz (show z ∈ K from ⟨abs_le.mp hxt, abs_le.mp hy⟩)

theorem layer_cake_identity {L : ℝ} (hT : 1 ≤ T L) (z : ℝ × ℝ) :
    rawDensity L z = ∫ t in max 1 (min (potential L z) (T L))..T L,
      beta L * t ^ (-beta L - 1) := by
  have hb : 0 < beta L := by unfold beta delta; positivity
  have hv := one_le_potential L z
  have ht : 0 < T L := by linarith
  rw [max_eq_right (le_min hv hT),
    layer_cake_point _ _ _ hb (by linarith [le_min hv hT]) (min_le_right _ _)]
  unfold rawDensity
  by_cases hz : potential L z ≤ T L
  · rw [min_eq_left hz, max_eq_left (sub_nonneg.mpr (rpow_le_rpow_of_nonpos (by linarith) hz (by linarith)))]
  · have h' : T L ≤ potential L z := le_of_not_ge hz
    rw [min_eq_right h', sub_self, max_eq_right (sub_nonpos.mpr (rpow_le_rpow_of_nonpos ht h' (by linarith)))]

end ReverseEntropy

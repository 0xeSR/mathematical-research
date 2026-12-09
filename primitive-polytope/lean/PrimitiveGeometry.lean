import PrimitivePolytope
import Mathlib.Analysis.Convex.Extreme

open Set
noncomputable section
namespace PrimitivePolytope

def base (m : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ∀ i : Fin m, 0 ≤ width m (i.val+1) p.1 p.2}

def lift (m : ℕ) : Set ((ℝ × ℝ) × (Fin m → ℝ)) :=
  {p | p.1 ∈ base m ∧ ∀ i, |p.2 i| ≤ width m (i.val+1) p.1.1 p.1.2}

private theorem width_affine (m : ℕ) (i : Fin m) {a b : ℝ} (hab : a+b=1)
    (x y : ℝ × ℝ) :
    width m (i.val+1) (a • x+b • y).1 (a • x+b • y).2 =
      a*width m (i.val+1) x.1 x.2 + b*width m (i.val+1) y.1 y.2 := by
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul, width]
  linear_combination -((m:ℝ)^2 + (((i.val+1:ℕ):ℝ))^2)*hab

/-- The vertex-lifting correspondence for the explicit polytopes. -/
theorem lift_extreme_iff {m : ℕ} {p : ℝ × ℝ} {u : Fin m → ℝ} :
    (p,u) ∈ (lift m).extremePoints ℝ ↔
      p ∈ (base m).extremePoints ℝ ∧ ∀ i, |u i| = width m (i.val+1) p.1 p.2 := by
  classical
  rw [mem_extremePoints, mem_extremePoints]
  constructor
  · rintro ⟨⟨hbase,hful⟩,hext⟩
    have hu (i : Fin m) : |u i| = width m (i.val+1) p.1 p.2 := by
      apply (hful i).antisymm
      by_contra! hs
      let ε := (width m (i.val+1) p.1 p.2 - |u i|)/2
      have hε : 0 < ε := by dsimp [ε]; linarith
      let v : Fin m → ℝ := Function.update u i (u i+ε)
      let w : Fin m → ℝ := Function.update u i (u i-ε)
      have hv : (p,v) ∈ lift m := by
        refine ⟨hbase,?_⟩
        intro j
        by_cases hij : j=i
        · subst j
          change |Function.update u i (u i+ε) i| ≤ _
          rw [Function.update_self]
          have hh := abs_add_le (u i) ε
          rw [abs_of_pos hε] at hh
          dsimp [ε] at hh
          linarith
        · exact by simpa [v, Function.update_of_ne hij] using hful j
      have hw : (p,w) ∈ lift m := by
        refine ⟨hbase,?_⟩
        intro j
        by_cases hij : j=i
        · subst j
          change |Function.update u i (u i-ε) i| ≤ _
          rw [Function.update_self]
          have h' := abs_add_le (u i) (-ε)
          rw [abs_neg, abs_of_pos hε, ← sub_eq_add_neg] at h'
          dsimp [ε] at h'
          linarith
        · exact by simpa [w, Function.update_of_ne hij] using hful j
      have hopen : (p,u) ∈ openSegment ℝ (p,v) (p,w) := by
        refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
        apply Prod.ext
        · simp only [Prod.fst_add,Prod.smul_fst]
          rw [← add_smul]
          norm_num
        · funext j
          change (1/2:ℝ)*v j+(1/2:ℝ)*w j=u j
          by_cases hj : j=i
          · subst j
            simp [v,w]; ring
          · simp [v,w,Function.update_of_ne hj]; ring
      have hvEq := congrArg (fun q : (ℝ × ℝ) × (Fin m → ℝ) => q.2 i)
        (hext _ hv _ hw hopen).1
      simp [v] at hvEq
      linarith
    refine ⟨⟨hbase,?_⟩,hu⟩
    rintro x hx y hy ⟨a,b,ha,hb,hab,hp⟩
    let sign (i : Fin m) : ℝ := if 0 ≤ u i then 1 else -1
    let v : Fin m → ℝ := fun i => sign i * width m (i.val+1) x.1 x.2
    let w : Fin m → ℝ := fun i => sign i * width m (i.val+1) y.1 y.2
    have hsign (i : Fin m) : |sign i| = 1 := by dsimp [sign]; split <;> norm_num
    have hv : (x,v) ∈ lift m := ⟨hx,fun i => by
      change |sign i * width m (i.val+1) x.1 x.2| ≤ _
      rw [abs_mul,hsign,one_mul,abs_of_nonneg (hx.2.2 i)]⟩
    have hw : (y,w) ∈ lift m := ⟨hy,fun i => by
      change |sign i * width m (i.val+1) y.1 y.2| ≤ _
      rw [abs_mul,hsign,one_mul,abs_of_nonneg (hy.2.2 i)]⟩
    have hseg : (p,u) ∈ openSegment ℝ (x,v) (y,w) := by
      refine ⟨a,b,ha,hb,hab,Prod.ext hp ?_⟩
      funext i
      change a * v i + b * w i = u i
      have hwidth := width_affine m i hab x y
      rw [hp] at hwidth
      calc
        _ = sign i * (a*width m (i.val+1) x.1 x.2 + b*width m (i.val+1) y.1 y.2) := by
          dsimp [v,w]; ring
        _ = sign i * |u i| := by rw [← hwidth,hu]
        _ = u i := by
          by_cases hs : 0 ≤ u i
          · simp [sign,hs,abs_of_nonneg hs]
          · simp [sign,hs,abs_of_neg (lt_of_not_ge hs)]
    exact ⟨congrArg Prod.fst (hext _ hv _ hw hseg).1,congrArg Prod.fst (hext _ hv _ hw hseg).2⟩
  · rintro ⟨⟨hp,hex⟩,hu⟩
    refine ⟨⟨hp,fun i => (hu i).le⟩,?_⟩
    rintro ⟨x,v⟩ ⟨hx,hv⟩ ⟨y,w⟩ ⟨hy,hw⟩ ⟨a,b,ha,hb,hab,hs⟩
    have hxy := hex x hx y hy ⟨a,b,ha,hb,hab,congrArg Prod.fst hs⟩
    obtain ⟨rfl,rfl⟩ := hxy
    have hcomp (i : Fin m) : a*v i+b*w i=u i := congrArg (fun z => z.2 i) hs
    have hcoord (i : Fin m) : v i=u i ∧ w i=u i := by
      have h₁ := abs_le.mp (hv i)
      have h₂ := abs_le.mp (hw i)
      dsimp only at h₁ h₂
      have h₃ := hu i
      have upper (x y z : ℝ) (hx : x ≤ z) (hy : y ≤ z)
          (h : a*x+b*y=z) : x=z ∧ y=z := by
        have hab' := congrArg (fun t => t*z) hab
        constructor
        · by_contra hn
          have hax := mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hx hn))
          have hby := mul_nonneg hb.le (sub_nonneg.mpr hy)
          nlinarith only [h,hax,hby,hab']
        · by_contra hn
          have hax := mul_nonneg ha.le (sub_nonneg.mpr hx)
          have hby := mul_pos hb (sub_pos.mpr (lt_of_le_of_ne hy hn))
          nlinarith only [h,hax,hby,hab']
      by_cases h0 : 0 ≤ u i
      · rw [abs_of_nonneg h0] at h₃
        exact upper _ _ _ (h₁.2.trans_eq h₃.symm) (h₂.2.trans_eq h₃.symm) (hcomp i)
      · rw [abs_of_neg (lt_of_not_ge h0)] at h₃
        have hh := upper (-v i) (-w i) (-u i) (by linarith [h₁.1]) (by linarith [h₂.1])
          (by linarith [hcomp i])
        exact ⟨neg_injective hh.1,neg_injective hh.2⟩
    exact ⟨Prod.ext rfl (funext fun i => (hcoord i).1),Prod.ext rfl (funext fun i => (hcoord i).2)⟩

abbrev positiveWidths (m : ℕ) (p : ℝ × ℝ) :=
  {i : Fin m // 0 < width m (i.val+1) p.1 p.2}

def overVertex (m : ℕ) (p : ℝ × ℝ) :=
  {u : Fin m → ℝ // (p,u) ∈ (lift m).extremePoints ℝ}

/-- A lifted base vertex has one independent binary choice for each positive width. -/
def fiberVertexEquiv {m : ℕ} {p : ℝ × ℝ} (hp : p ∈ (base m).extremePoints ℝ) :
    overVertex m p ≃ (positiveWidths m p → Bool) := by
  classical
  let w (i : Fin m) := width m (i.val+1) p.1 p.2
  have hw (i) : 0 ≤ w i := (extremePoints_subset hp).2.2 i
  let toSign (u : overVertex m p) (i : positiveWidths m p) := decide (0 ≤ u.val i.val)
  let toVertex (s : positiveWidths m p → Bool) : overVertex m p := ⟨fun i =>
      if h : 0 < w i then if s ⟨i,h⟩ then w i else -w i else 0, by
    refine lift_extreme_iff.mpr ⟨hp,?_⟩
    intro i
    change |(if h : 0 < w i then if s ⟨i,h⟩ then w i else -w i else 0)| = w i
    split_ifs with h hs
    · exact abs_of_nonneg (hw i)
    · rw [abs_neg,abs_of_nonneg (hw i)]
    · have hzero : w i = 0 := le_antisymm (le_of_not_gt h) (hw i)
      simp [hzero]⟩
  refine ⟨toSign,toVertex,?_,?_⟩
  · intro u
    apply Subtype.ext
    funext i
    have he : |u.val i| = w i := (lift_extreme_iff.mp u.property).2 i
    change (if h : 0 < w i then if decide (0 ≤ u.val i) then w i else -w i else 0) = u.val i
    by_cases hh : 0 < w i
    · rw [dif_pos hh]
      by_cases h : 0 ≤ u.val i
      · simpa [h,abs_of_nonneg h] using he.symm
      · have hn := abs_of_neg (lt_of_not_ge h)
        simp [h]
        linarith
    · have he' : |u.val i| = 0 := he.trans (le_antisymm (le_of_not_gt hh) (hw i))
      rw [dif_neg hh,(abs_eq_zero.mp he')]
  · intro s
    funext i
    have hi : 0 < w i.val := i.property
    change decide (0 ≤ (if h : 0 < w i.val then if s ⟨i.val,h⟩ then w i.val else -w i.val else 0)) = s i
    rw [dif_pos hi]
    change decide (0 ≤ (if s i then w i.val else -w i.val)) = s i
    cases s i with
    | false => simpa only [Bool.false_eq_true, if_false, decide_eq_false_iff_not, not_le] using (neg_lt_zero.mpr hi)
    | true => simpa only [if_true, decide_eq_true_eq] using hi.le

/-- The finite vertex count above a base vertex. -/
theorem fiber_vertex_count {m : ℕ} {p : ℝ × ℝ} (hp : p ∈ (base m).extremePoints ℝ) :
    Nat.card (overVertex m p) = 2^(Nat.card (positiveWidths m p)) := by
  classical
  let : Fintype (positiveWidths m p) := Fintype.ofFinite _
  rw [Nat.card_congr (fiberVertexEquiv hp),Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simp


inductive Facet (m : ℕ)
  | x | y | upper (i : Fin m) | lower (i : Fin m)
  deriving DecidableEq

def feasibleExcept {m : ℕ} (deleted : Facet m)
    (p : (ℝ × ℝ) × (Fin m → ℝ)) : Prop :=
  (deleted ≠ .x → 0 ≤ p.1.1) ∧ (deleted ≠ .y → 0 ≤ p.1.2) ∧
  (∀ i, deleted ≠ .upper i → p.2 i ≤ width m (i.val+1) p.1.1 p.1.2) ∧
  (∀ i, deleted ≠ .lower i → -p.2 i ≤ width m (i.val+1) p.1.1 p.1.2)

def outwardCoordinate {m : ℕ} : Facet m → ((ℝ × ℝ) × (Fin m → ℝ)) → ℝ
  | .x, p => -p.1.1
  | .y, p => -p.1.2
  | .upper i, p => p.2 i
  | .lower i, p => -p.2 i

/-- After any displayed halfspace is removed, the outward coordinate is unbounded. -/
theorem deletion_unbounded (m : ℕ) (deleted : Facet m) (C : ℝ) :
    ∃ p, feasibleExcept deleted p ∧ C < outwardCoordinate deleted p := by
  classical
  let t := max C 0+1
  have ht : 0 ≤ t := by dsimp [t]; linarith [le_max_right C 0]
  have hC : C < t := by dsimp [t]; linarith [le_max_left C 0]
  have hzero (j : Fin m) : 0 ≤ width m (j.val+1) 0 0 := by
    simp only [width, mul_zero, sub_zero]
    positivity
  cases deleted with
  | x =>
    refine ⟨((-t,0),fun _ => 0),⟨by simp,by simp,?_,?_⟩,?_⟩
    · intro i _
      simpa using (hzero i).trans (base_recession (i.val+1) 0 0 t m ht).1
    · intro i _
      simpa using (hzero i).trans (base_recession (i.val+1) 0 0 t m ht).1
    · simpa [outwardCoordinate] using hC
  | y =>
    refine ⟨((0,-t),fun _ => 0),⟨by simp,by simp,?_,?_⟩,?_⟩
    · intro i _
      simpa using (hzero i).trans (base_recession (i.val+1) 0 0 t m ht).2
    · intro i _
      simpa using (hzero i).trans (base_recession (i.val+1) 0 0 t m ht).2
    · simpa [outwardCoordinate] using hC
  | upper i =>
    refine ⟨((0,0),fun j => if j=i then t else 0),⟨by simp,by simp,?_,?_⟩,?_⟩
    · intro j hne
      simpa [show j ≠ i by rintro rfl; exact hne rfl] using hzero j
    · intro j _
      have hz := hzero j
      change -(if j=i then t else 0) ≤ _
      split <;> linarith
    · simpa [outwardCoordinate] using hC
  | lower i =>
    refine ⟨((0,0),fun j => if j=i then -t else 0),⟨by simp,by simp,?_,?_⟩,?_⟩
    · intro j _
      have hz := hzero j
      change (if j=i then -t else 0) ≤ _
      split <;> linarith
    · intro j hne
      simpa [show j ≠ i by rintro rfl; exact hne rfl] using hzero j
    · simpa [outwardCoordinate] using hC

/-- Every coordinate of the original intersection is bounded. -/
theorem lift_coordinate_bounds {m : ℕ} (hm : 0 < m)
    {p : (ℝ × ℝ) × (Fin m → ℝ)} (hp : p ∈ lift m) :
    p.1.1 ≤ (m:ℝ)^2+1 ∧ p.1.2 ≤ (m:ℝ)^2+1 ∧
      ∀ i, |p.2 i| ≤ (m:ℝ)^2+(m:ℝ)^2 := by
  obtain ⟨⟨hx,hy,hb⟩,hu⟩ := hp
  have hfirst := hb ⟨0,hm⟩
  norm_num [width] at hfirst
  refine ⟨by linarith,by linarith,?_⟩
  intro i
  have hi : ((i.val+1:ℕ):ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  have hi0 : 0 ≤ ((i.val+1:ℕ):ℝ) := by positivity
  apply (hu i).trans
  unfold width
  nlinarith [mul_nonneg hi0 hx,mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ (m:ℝ)+((i.val+1:ℕ):ℝ) by positivity)]


/-- A strict point for every halfspace in the elementary family. -/
theorem strict_feasible_quarter (m : ℕ) :
    (0:ℝ) < 1/4 ∧ (0:ℝ) < 1/4 ∧
      ∀ i : Fin m, 0 < width m (i.val+1) (1/4) (1/4) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro i
  have hi : (1:ℝ) ≤ ((i.val+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_pos i.val)
  unfold width
  nlinarith [sq_nonneg (m:ℝ), mul_nonneg (sub_nonneg.mpr hi)
    (show 0 ≤ ((i.val+1:ℕ):ℝ) by positivity)]

private def pathMatchingWeight (weight : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | 1, 0 => 1
  | 1, _+1 => 0
  | j+2, 0 => pathMatchingWeight weight (j+1) 0
  | j+2, k+1 =>
      pathMatchingWeight weight (j+1) (k+1) +
        weight j * weight (j+1) * pathMatchingWeight weight j k

/-- Exact evaluation of the recurrence for the 35-vertex cycle example. -/
theorem cyclic_recurrence_values :
    pathMatchingWeight (fun j => if j < 6 then 2 else 1) 35 3 +
      2 * pathMatchingWeight (fun j => if j+1 < 6 then 2 else 1) 33 2 = 15744 ∧
    (2:ℕ)^23 * 15744 = 132070244352 := by
  constructor <;> decide

end PrimitivePolytope

#print axioms PrimitivePolytope.lift_extreme_iff
#print axioms PrimitivePolytope.fiber_vertex_count
#print axioms PrimitivePolytope.deletion_unbounded
#print axioms PrimitivePolytope.lift_coordinate_bounds
#print axioms PrimitivePolytope.strict_feasible_quarter
#print axioms PrimitivePolytope.cyclic_recurrence_values

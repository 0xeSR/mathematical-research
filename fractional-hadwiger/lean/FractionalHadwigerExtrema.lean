import FractionalHadwigerCore
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-! The real infimum and supremum in the core are attained, as required by
the minimum and maximum formulations in the papers. -/

open scoped BigOperators

noncomputable section
namespace FractionalHadwiger

variable {V : Type} [Fintype V] [DecidableEq V]

private def unitBox (V : Type) : Set (Finset V → ℝ) :=
  {w | ∀ S, w S ∈ Set.Icc 0 1}

private def boxedValues (valid : Finset (Finset V) → Prop)
    (constraints : Finset (Finset V) → Set (Finset V → ℝ)) : Set ℝ :=
  ⋃ B : Subtype valid, (fun w => ∑ S ∈ B.val, w S) '' (unitBox V ∩ constraints B.val)

omit [DecidableEq V] in
private theorem compact_boxedValues (valid : Finset (Finset V) → Prop)
    (constraints : Finset (Finset V) → Set (Finset V → ℝ))
    (hc : ∀ B, IsClosed (constraints B)) : IsCompact (boxedValues valid constraints) := by
  have hbox : IsCompact (unitBox V) := isCompact_pi_infinite fun _ => isCompact_Icc
  exact isCompact_iUnion fun B => (hbox.inter_right (hc B.val)).image
    (continuous_finsetSum _ fun S _ => continuous_apply S)

omit [Fintype V] in
private theorem continuous_load (B : Finset (Finset V)) (v : V) :
    Continuous (fun w : Finset V → ℝ => load B w v) := by
  unfold load
  apply continuous_finsetSum
  intro S _
  by_cases hv : v ∈ S
  · simpa [hv] using (continuous_apply S : Continuous (fun w : Finset V → ℝ => w S))
  · simpa [hv] using (continuous_const : Continuous (fun _ : Finset V → ℝ => (0 : ℝ)))

private def packingConstraints (B : Finset (Finset V)) : Set (Finset V → ℝ) :=
  {w | ∀ v, load B w v ≤ 1}

private def coloringConstraints (B : Finset (Finset V)) : Set (Finset V → ℝ) :=
  {w | ∀ v, 1 ≤ load B w v}

omit [Fintype V] in
private theorem packingConstraints_closed (B : Finset (Finset V)) :
    IsClosed (packingConstraints B) := by
  have heq : packingConstraints B = ⋂ v : V, {w | load B w v ≤ 1} := by
    ext w
    simp [packingConstraints]
  rw [heq]
  exact isClosed_iInter fun v => isClosed_le (continuous_load B v) continuous_const

omit [Fintype V] in
private theorem coloringConstraints_closed (B : Finset (Finset V)) :
    IsClosed (coloringConstraints B) := by
  have heq : coloringConstraints B = ⋂ v : V, {w | 1 ≤ load B w v} := by
    ext w
    simp [coloringConstraints]
  rw [heq]
  exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_load B v)

/-- The fractional Hadwiger number is an actual maximum packing weight. -/
theorem fractional_hadwiger_isGreatest (G : SimpleGraph V) :
    IsGreatest (packingValues G) (fractionalHadwigerNumber G) := by
  classical
  have hvalues : packingValues G = boxedValues (IsBramble G) packingConstraints := by
    ext r
    constructor
    · rintro ⟨B, w, h, rfl⟩
      let u : Finset V → ℝ := fun S => if S ∈ B then w S else 0
      have hagree : ∀ S ∈ B, u S = w S := fun S hS => if_pos hS
      have hbox : u ∈ unitBox V := by
        intro S
        by_cases hS : S ∈ B
        · rw [hagree S hS]
          refine ⟨h.2.1 S hS, ?_⟩
          obtain ⟨v⟩ := (h.1.1 S hS).nonempty
          have hv : v.val ∈ S := v.property
          have hle := Finset.single_le_sum
            (f := fun T : Finset V => if v.val ∈ T then w T else 0)
            (fun T hT => by split <;> first | exact h.2.1 T hT | exact le_rfl) hS
          rw [if_pos hv] at hle
          exact hle.trans (h.2.2 v.val)
        · simp [u, hS]
      have hc : u ∈ packingConstraints B := by
        intro v
        have heq : load B u v = load B w v := by
          unfold load
          exact Finset.sum_congr rfl fun S hS => by rw [hagree S hS]
        rw [heq]
        exact h.2.2 v
      exact Set.mem_iUnion.2 ⟨⟨B, h.1⟩, u, ⟨hbox, hc⟩, Finset.sum_congr rfl hagree⟩
    · intro hr
      obtain ⟨B, w, ⟨hbox, hc⟩, rfl⟩ := Set.mem_iUnion.1 hr
      exact ⟨B.val, w, ⟨B.property, fun S _ => (hbox S).1, hc⟩, rfl⟩
  have hcompact : IsCompact (packingValues G) :=
    hvalues ▸ compact_boxedValues (IsBramble G) packingConstraints packingConstraints_closed
  obtain ⟨r, hr⟩ := hcompact.exists_isGreatest (packingValues_nonempty G)
  simpa only [fractionalHadwigerNumber, hr.csSup_eq] using hr

/-- The fractional chromatic number is an actual minimum coloring weight. -/
theorem fractional_chromatic_isLeast (G : SimpleGraph V) :
    IsLeast (coloringValues G) (fractionalChromaticNumber G) := by
  classical
  let valid : Finset (Finset V) → Prop := fun B => ∀ S ∈ B, G.IsIndepSet (S : Set V)
  let values := boxedValues valid coloringConstraints
  have hsubset : values ⊆ coloringValues G := by
    intro r hr
    obtain ⟨B, w, ⟨hbox, hc⟩, rfl⟩ := Set.mem_iUnion.1 hr
    exact ⟨B.val, w, ⟨B.property, fun S _ => (hbox S).1, hc⟩, rfl⟩
  have himprove : ∀ r ∈ coloringValues G, ∃ t ∈ values, t ≤ r := by
    rintro r ⟨B, w, h, rfl⟩
    let u : Finset V → ℝ := fun S => if S ∈ B then min (w S) 1 else 0
    have hbox : u ∈ unitBox V := by
      intro S
      by_cases hS : S ∈ B
      · simp only [u, if_pos hS, Set.mem_Icc]
        exact ⟨le_min (h.2.1 S hS) zero_le_one, min_le_right _ _⟩
      · simp [u, hS]
    have hc : u ∈ coloringConstraints B := by
      intro v
      by_cases hlarge : ∃ S ∈ B, v ∈ S ∧ 1 < w S
      · obtain ⟨S, hS, hv, hw⟩ := hlarge
        have hle := Finset.single_le_sum
          (f := fun T : Finset V => if v ∈ T then u T else 0)
          (fun T _ => by split <;> first | exact (hbox T).1 | exact le_rfl) hS
        have hu : u S = 1 := by simp [u, hS, min_eq_right hw.le]
        rw [if_pos hv, hu] at hle
        exact hle
      · have heq : load B u v = load B w v := by
          unfold load
          apply Finset.sum_congr rfl
          intro S hS
          by_cases hv : v ∈ S
          · have hle : w S ≤ 1 := le_of_not_gt fun hw => hlarge ⟨S, hS, hv, hw⟩
            simp [hv, u, hS, min_eq_left hle]
          · simp [hv]
        exact heq ▸ h.2.2 v
    refine ⟨∑ S ∈ B, u S, Set.mem_iUnion.2 ⟨⟨B, h.1⟩, u, ⟨hbox, hc⟩, rfl⟩, ?_⟩
    exact Finset.sum_le_sum fun S hS => by simp [u, hS]
  obtain ⟨r, hr⟩ := coloringValues_nonempty G
  obtain ⟨t, ht, _⟩ := himprove r hr
  obtain ⟨s, hs⟩ := (compact_boxedValues valid coloringConstraints
    coloringConstraints_closed).exists_isLeast ⟨t, ht⟩
  have hleast : IsLeast (coloringValues G) s := ⟨hsubset hs.1, fun r hr => by
    obtain ⟨t, ht, htr⟩ := himprove r hr
    exact (hs.2 ht).trans htr⟩
  simpa only [fractionalChromaticNumber, hleast.csInf_eq] using hleast

end FractionalHadwiger

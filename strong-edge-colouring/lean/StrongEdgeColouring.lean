import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Prod

namespace StrongEdgeColouring

/-- A pendant colour class has at most two edges when its parents form an
independent set, the core has independence number at most two, and no two
edges of the class have the same parent. -/
theorem pendant_colour_count {V B C : Type*} [Fintype V] [Fintype B] [Fintype C]
    [DecidableEq V] [DecidableEq C] (adj : V → V → Prop) (colour : V × B → C)
    (hα : ∀ s : Finset V, (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ adj x y) → s.card ≤ 2)
    (hconflict : ∀ p q : V × B, colour p = colour q → p ≠ q →
      p.1 ≠ q.1 ∧ ¬ adj p.1 q.1) :
    Fintype.card V * Fintype.card B ≤ 2 * Fintype.card C := by
  classical
  have bound := Finset.card_le_mul_card_image_of_maps_to
    (f := colour) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) 2 (fun c _ => by
      let edges := (Finset.univ : Finset (V × B)).filter (fun p => colour p = c)
      have hcol (p : V × B) (hp : p ∈ edges) : colour p = c :=
        (Finset.mem_filter.mp hp).2
      have hinj : Set.InjOn (fun p : V × B => p.1) (edges : Set (V × B)) := by
        intro p hp q hq hpq
        by_contra hn
        exact (hconflict p q ((hcol p hp).trans (hcol q hq).symm) hn).1 hpq
      rw [← Finset.card_image_of_injOn hinj]
      apply hα
      intro x hx y hy hxy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact (hconflict p q ((hcol p hp).trans (hcol q hq).symm)
        (fun eq => hxy (congrArg Prod.fst eq))).2)
  simpa using bound

theorem connected_matching_count (a b c n m : ℕ)
    (hsize : a + 2*b + 3*c ≤ n) (hmatch : a/2 + b ≤ m) :
    3*(a+b+c) ≤ n + 4*m + 2 := by omega

theorem quantitative_violation {n D : ℕ} (hn : 8 ≤ n) (hD : D ≤ 101*n) :
    let k := ⌈(26 : ℝ) * n / 75 + 2/3⌉
    ((k : ℝ) - 1/2) * D < 50 * (n : ℝ)^2 := by
  dsimp
  let U : ℝ := 26 * n / 75 + 2/3
  change ((⌈U⌉ : ℤ) - (1/2 : ℝ)) * D < _
  have hk : (⌈U⌉ : ℝ) < U + 1 := Int.ceil_lt_add_one U
  have hn' : 8 ≤ (n : ℝ) := by exact_mod_cast hn
  have hD' : (D : ℝ) ≤ 101*n := by exact_mod_cast hD
  have hu : 0 ≤ U + 1/2 := by dsimp [U]; linarith
  calc
    ((⌈U⌉ : ℝ) - 1/2) * D ≤ (U + 1/2) * D :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (U + 1/2) * (101*n) := mul_le_mul_of_nonneg_left hD' hu
    _ < 50 * (n : ℝ)^2 := by dsimp [U]; nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (n : ℝ) by positivity)]

end StrongEdgeColouring

#print axioms StrongEdgeColouring.pendant_colour_count
#print axioms StrongEdgeColouring.connected_matching_count
#print axioms StrongEdgeColouring.quantitative_violation

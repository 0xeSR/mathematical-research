import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic

namespace PrimitivePolytope

def width (m i : ℕ) (x y : ℝ) : ℝ := m^2 + i^2 - 2*i*x-y

theorem intersection_slack (m i j k : ℕ) :
    width m k (((i:ℝ)+j)/2) ((m:ℝ)^2-(i:ℝ)*j) = ((k:ℝ)-i)*((k:ℝ)-j) := by
  unfold width
  ring

theorem adjacent_intersection_feasible (m i k : ℕ) :
    0 ≤ width m k ((i:ℝ)+1/2) ((m:ℝ)^2-(i:ℝ)*(i+1)) := by
  have h := intersection_slack m i (i+1) k
  push_cast at h
  rw [show (i:ℝ)+1/2 = ((i:ℝ)+((i:ℝ)+1))/2 by ring, h]
  rcases le_or_gt k i with hle | hgt
  · have hr : (k : ℝ) ≤ i := by exact_mod_cast hle
    apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
  · have hr : (i : ℝ)+1 ≤ k := by exact_mod_cast hgt
    apply mul_nonneg <;> linarith

theorem nonadjacent_intersection_infeasible {m i j : ℕ} (hij : i+1 < j) :
    width m (i+1) (((i:ℝ)+j)/2) ((m:ℝ)^2-(i:ℝ)*j) < 0 := by
  rw [intersection_slack]
  push_cast
  have h : (i:ℝ)+1 < j := by exact_mod_cast hij
  apply mul_neg_of_pos_of_neg <;> linarith

theorem elementary_count_formula {m : ℕ} (hm : 2 ≤ m) :
    2^m + 2*2^(m-1) + (m-1)*2^(m-2) = (m+7)*2^(m-2) := by
  have h₁ : m = (m-2)+2 := by omega
  have h₂ : m-1 = (m-2)+1 := by omega
  calc
    _ = 2^((m-2)+2) + 2*2^((m-2)+1) + (m-1)*2^(m-2) := by rw [← h₁, ← h₂]
    _ = (m+7)*2^(m-2) := by
      rw [pow_add, pow_add]
      have hs : m-1 + 1 = m := by omega
      nlinarith only [congrArg (fun a : ℕ => a*2^(m-2)) hs]

theorem checked_vertex_count_values :
    (9+7)*2^(9-2) = 2^(11:ℕ) ∧ (10+7)*2^(10-2) = 4352 ∧ 2^(12:ℕ) < 4352 := by
  norm_num

theorem cyclic_rate_arithmetic :
    ((54:ℚ)/25)^35 < (2:ℚ)^15 * 3^81 / 5^45 := by norm_num

/-- At the intersection of nonnegative-coordinate facets and signed fiber
inequalities, the negative base-coordinate directions relax every fiber row. -/
theorem base_recession (i : ℕ) (x y t : ℝ) (m : ℕ) (ht : 0 ≤ t) :
    width m i x y ≤ width m i (x-t) y ∧
    width m i x y ≤ width m i x (y-t) := by
  unfold width
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ (i:ℝ) by positivity) ht]
  · linarith

/-- Removing one signed inequality allows unbounded motion in its direction,
while preserving the inequality of the opposite sign. -/
theorem signed_fiber_recession (u w t : ℝ) (ht : 0 ≤ t) :
    (-u ≤ w → -(u+t) ≤ w) ∧ (u ≤ w → u-t ≤ w) := by
  constructor <;> intro h <;> linarith

end PrimitivePolytope

#print axioms PrimitivePolytope.intersection_slack
#print axioms PrimitivePolytope.adjacent_intersection_feasible
#print axioms PrimitivePolytope.nonadjacent_intersection_infeasible
#print axioms PrimitivePolytope.elementary_count_formula
#print axioms PrimitivePolytope.checked_vertex_count_values
#print axioms PrimitivePolytope.cyclic_rate_arithmetic

#print axioms PrimitivePolytope.base_recession
#print axioms PrimitivePolytope.signed_fiber_recession

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Real Set MeasureTheory
open scoped Interval

noncomputable section
namespace ReverseEntropy

def delta (L : ℝ) : ℝ := 1 / (100 * L^2)
def beta (L : ℝ) : ℝ := 2 + delta L
def S : ℝ := exp 100
def R (L : ℝ) : ℝ := L^2 * S
def T (L : ℝ) : ℝ := R L * exp (4 / delta L)
def width (L t : ℝ) : ℝ := min (L * t) ((t + (L^2 - 1) * S) / L)
def potential (L : ℝ) (z : ℝ × ℝ) : ℝ :=
  max (max 1 (|z.1| / L)) (max |z.2| (L * |z.1| - (L^2 - 1) * S))
def rawDensity (L : ℝ) (z : ℝ × ℝ) : ℝ :=
  max (potential L z ^ (-beta L) - T L ^ (-beta L)) 0

theorem one_le_S : 1 ≤ S := by
  unfold S
  exact (Real.one_le_exp_iff).mpr (by norm_num)

theorem width_piecewise (L t : ℝ) (hL : 1 ≤ L) :
    width L t = if t ≤ S then L*t else (t + (L^2-1)*S)/L := by
  have hp : 0 < L := by linarith
  have hL2 : 0 ≤ L^2 - 1 := by nlinarith
  unfold width
  split_ifs with ht
  · apply min_eq_left
    apply (le_div_iff₀ hp).mpr
    nlinarith [mul_nonneg hL2 (sub_nonneg.mpr ht)]
  · apply min_eq_right
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg hL2 (sub_nonneg.mpr (le_of_not_ge ht))]

theorem width_of_ge (L t : ℝ) (hL : 1 ≤ L) (h : S ≤ t) :
    width L t = (t + (L^2-1)*S)/L := by
  rcases eq_or_lt_of_le h with rfl | hs
  · rw [width_piecewise L S hL, if_pos le_rfl]
    apply (eq_div_iff (by linarith : L ≠ 0)).mpr
    ring
  · rw [width_piecewise L t hL, if_neg hs.not_ge]

theorem sublevel_rect (L t : ℝ) (hL : 0 < L) (ht : 1 ≤ t) (z : ℝ × ℝ) :
    potential L z ≤ t ↔ |z.1| ≤ width L t ∧ |z.2| ≤ t := by
  simp only [potential, width, max_le_iff, ht, true_and, le_min_iff,
    div_le_iff₀ hL, le_div_iff₀ hL]
  constructor <;> intro h
  · rcases h with ⟨hx, hy, hz⟩
    exact ⟨⟨by simpa only [mul_comm t L] using hx,
      by linarith [show |z.1| * L = L * |z.1| by ring]⟩, hy⟩
  · rcases h with ⟨⟨hx, hz⟩, hy⟩
    exact ⟨by simpa only [mul_comm t L] using hx, hy,
      by linarith [show |z.1| * L = L * |z.1| by ring]⟩

theorem one_le_potential (L : ℝ) (z : ℝ × ℝ) : 1 ≤ potential L z :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem density_even (L : ℝ) (z : ℝ × ℝ) : rawDensity L (-z) = rawDensity L z := by
  simp [rawDensity, potential]

theorem continuous_potential (L : ℝ) : Continuous (potential L) := by
  unfold potential
  fun_prop

theorem convex_potential (L : ℝ) (hL : 0 < L) : ConvexOn ℝ univ (potential L) := by
  have hc (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) : ConvexOn ℝ univ (fun z => |f z|) := by
    simpa only [Function.comp_def, Real.norm_eq_abs, Set.preimage_univ] using
      (convexOn_univ_norm (E := ℝ)).comp_linearMap f
  have hx := hc (LinearMap.fst ℝ ℝ ℝ)
  have hy := hc (LinearMap.snd ℝ ℝ ℝ)
  have hx' : ConvexOn ℝ univ (fun z : ℝ × ℝ => |z.1| / L) := by
    simpa [div_eq_mul_inv, mul_comm] using hx.smul (inv_nonneg.mpr hL.le)
  have hz : ConvexOn ℝ univ (fun z : ℝ × ℝ => L * |z.1| - (L^2-1)*S) := by
    have he : (fun z : ℝ × ℝ => L * |z.1| - (L^2-1)*S) =
        (L • (fun z : ℝ × ℝ => |z.1|)) + (fun _ => -((L^2-1)*S)) := by
      funext z
      exact sub_eq_add_neg _ _
    rw [he]
    exact (hx.smul hL.le).add (convexOn_const _ convex_univ)
  exact ((convexOn_const 1 convex_univ).sup hx').sup (hy.sup hz)

theorem layer_cake_point (b u v : ℝ) (hb : 0 < b) (hu : 0 < u) (hv : u ≤ v) :
    (∫ t in u..v, b * t ^ (-b-1)) = u ^ (-b) - v ^ (-b) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow]
  · rw [show -b - 1 + 1 = -b by ring]
    field_simp
    ring
  · right
    refine ⟨by linarith, ?_⟩
    rw [uIcc_of_le hv]
    intro hz
    linarith [hz.1]

end ReverseEntropy

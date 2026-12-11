import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped BigOperators

namespace MerinoWelsh

noncomputable abbrev q : ℝ := 13/4
noncomputable abbrev boundary : ℝ := 29/5

theorem midpoint_certificates :
    (707/500 : ℚ)^2 < 2 ∧ (2 : ℚ) < (283/200)^2 ∧
    (923/1000 : ℚ)^2 < (2 + 707/500)/4 ∧ (2+(283/200:ℚ))/4 < (37/40)^2 ∧
    (19/50 : ℚ)^2 < (2-283/200)/4 ∧ (2-(707/500:ℚ))/4 < (48/125)^2 ∧
    2-(923/1000:ℚ) < (37/25+25/37)/2 ∧
    2-(19/50:ℚ) < (29/10+10/29)/2 ∧
    2-(-48/125:ℚ) < (91/20+20/91)/2 ∧
    2-(-37/40:ℚ) < (142/25+25/142)/2 ∧
    (37/25:ℚ)*(29/10)*(91/20)*(142/25) < (13/4)^4 := by
  norm_num

/-- The four actual cosine values in the midpoint table exceed the rational
lower bounds. Periodicity and the sine complement give the last three values. -/
theorem midpoint_cosine_bounds :
    (923/1000 : ℝ) < Real.cos (Real.pi/8) ∧
    (19/50 : ℝ) < Real.cos (3*Real.pi/8) ∧
    (-48/125 : ℝ) < Real.cos (5*Real.pi/8) ∧
    (-37/40 : ℝ) < Real.cos (7*Real.pi/8) := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg 2
  have hlo : (707/500 : ℝ) < √2 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (707/500:ℝ) + √2 by positivity)]
  have hhi : √2 < (283/200 : ℝ) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ √2 + (283/200:ℝ) by positivity)]
  have hp := Real.sq_sqrt (show 0 ≤ 2 + √(2:ℝ) by positivity)
  have hm := Real.sq_sqrt (show 0 ≤ 2 - √(2:ℝ) by linarith)
  rw [show 3*Real.pi/8 = Real.pi/2 - Real.pi/8 by ring, Real.cos_pi_div_two_sub,
    show 5*Real.pi/8 = Real.pi - (Real.pi/2 - Real.pi/8) by ring, Real.cos_pi_sub,
    Real.cos_pi_div_two_sub, show 7*Real.pi/8 = Real.pi - Real.pi/8 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_eight, Real.sin_pi_div_eight]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra! h
  · nlinarith [Real.sqrt_nonneg (2 + √(2:ℝ)),
      mul_self_le_mul_self (Real.sqrt_nonneg _) (show √(2 + √(2:ℝ)) ≤ 923/500 by linarith)]
  · nlinarith [Real.sqrt_nonneg (2 - √(2:ℝ)),
      mul_self_le_mul_self (Real.sqrt_nonneg _) (show √(2 - √(2:ℝ)) ≤ 19/25 by linarith)]
  · nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 96/125)
      (show (96/125:ℝ) ≤ √(2 - √(2:ℝ)) by linarith)]
  · nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 37/20)
      (show (37/20:ℝ) ≤ √(2 + √(2:ℝ)) by linarith)]

theorem grid_radical_bounds :
    boundary < (1 + √(2:ℝ))^2 ∧ (2 + √(3:ℝ))^2 < 14 := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · by_contra! h
    have hs : √(2:ℝ) ≤ 7/5 := by dsimp [boundary] at h; nlinarith
    nlinarith [mul_self_le_mul_self (Real.sqrt_nonneg _) hs]
  · by_contra! h
    have hs : (7/4:ℝ) ≤ √3 := by nlinarith
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 7/4) hs]

/-- There are six mixed spoke directions, each with exactly two opposite pairs. -/
theorem mixed_spoke_directions :
    let patterns := [false, true].flatMap (fun x =>
      [false, true].flatMap (fun y => [false, true].map (fun z => (x,y,z))))
    let mixed := patterns.filter (fun (x,y,z) => (x != y) || (x != z))
    mixed.length = 6 ∧ mixed.all (fun (x,y,z) =>
      ([x != y, x != z, y != z].filter id).length == 2) = true := by
  decide

/-- If every orientation can be extended in three ways and the good
orientations each add another extension, this is the local factor. -/
theorem orientation_factor {old good extended : ℝ}
    (hgood : old ≤ 4*good) (hext : 3*old+good ≤ extended) :
    q*old ≤ extended := by norm_num [q] at *; linarith

noncomputable def gridA (r s : ℕ) : ℝ := 2^(r+s-2)*q^((r-1)*(s-1))
noncomputable def gridC (r s : ℕ) : ℝ := 2*3^(r+s-4)*4^(r+s-5)*q^((r-3)*(s-3))
noncomputable def ladderC (s : ℕ) : ℝ := 2*3^(s-2)

def TreeEstimate (r s : ℕ) (τ : ℝ) : Prop :=
  τ^2 * ((r:ℝ)*boundary^(r+s-1)) < q^(2*(r*s))

/-- Scalar comparison for the acyclic count, given the two estimates. -/
theorem grid_acyclic_from_bounds {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {A τ : ℝ} (ha : gridA r s ≤ A) (ht : TreeEstimate r s τ) : τ < A := by
  rcases Nat.exists_eq_add_of_le hr with ⟨r, rfl⟩
  rcases Nat.exists_eq_add_of_le hs with ⟨s, rfl⟩
  simp only [TreeEstimate] at ht
  have hA0 : 0 ≤ A := (show 0 ≤ gridA (2+r) (2+s) by unfold gridA; positivity).trans ha
  have hR : (2+r)+(2+s)-2 = 2+(r+s) := by omega
  have hB : (2+r)+(2+s)-1 = 3+(r+s) := by omega
  have hI : (2+r-1)*(2+s-1) = (1+r)*(1+s) := by congr 1 <;> omega
  have hexp : 2*((2+r)*(2+s)) = 6+2*(r+s)+2*((1+r)*(1+s)) := by ring
  have hcoef : (2:ℝ) ≤ (↑(2+r):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hgeom : q^2 ≤ 4*boundary := by norm_num [q,boundary]
  have hn : q^6 < 32*boundary^3 := by norm_num [q,boundary]
  have hpow := pow_le_pow_left₀ (show (0:ℝ) ≤ q^2 by positivity) hgeom (r+s)
  have hstrict : q^(2*((2+r)*(2+s))) <
      (gridA (2+r) (2+s))^2 * ((↑(2+r):ℝ)*boundary^((2+r)+(2+s)-1)) := by
    rw [hexp, pow_add, pow_add, pow_mul q 2 (r+s), gridA, hR, hB, hI]
    calc
      q^6*(q^2)^(r+s)*q^(2*((1+r)*(1+s))) <
          (32*boundary^3)*(q^2)^(r+s)*q^(2*((1+r)*(1+s))) := by
            apply mul_lt_mul_of_pos_right
            · apply mul_lt_mul_of_pos_right hn; positivity
            · positivity
      _ ≤ (32*boundary^3)*(4*boundary)^(r+s)*q^(2*((1+r)*(1+s))) := by gcongr
      _ = (2^(2+(r+s))*q^((1+r)*(1+s)))^2*(2*boundary^(3+(r+s))) := by
          rw [pow_add (2:ℝ), pow_add boundary, mul_pow, mul_pow, mul_pow]
          rw [show ((2:ℝ)^(r+s))^2 = 4^(r+s) by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
          rw [pow_mul q 2, ← pow_mul, Nat.mul_comm 2]
          norm_num
          ring
      _ ≤ _ := by gcongr
  have hsquare : (gridA (2+r) (2+s))^2 ≤ A^2 := by
    apply pow_le_pow_left₀ _ ha
    unfold gridA; positivity
  by_contra! h
  have hh := pow_le_pow_left₀ hA0 h 2
  have hmul := mul_le_mul_of_nonneg_right (hsquare.trans hh)
    (show 0 ≤ ((↑(2+r):ℝ)*boundary^((2+r)+(2+s)-1)) by positivity)
  exact (not_lt_of_ge (hmul.trans ht.le)) hstrict

/-- Scalar product comparison for grids with at least three rows and columns. -/
theorem grid_product_from_bounds {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    {A C τ : ℝ} (ha : gridA r s ≤ A) (hc : gridC r s ≤ C)
    (ht : TreeEstimate r s τ) : τ^2 < A*C := by
  rcases Nat.exists_eq_add_of_le hr with ⟨r, rfl⟩
  rcases Nat.exists_eq_add_of_le hs with ⟨s, rfl⟩
  simp only [TreeEstimate] at ht
  have hk2 : (3+r)+(3+s)-2 = 4+(r+s) := by omega
  have hk4 : (3+r)+(3+s)-4 = 2+(r+s) := by omega
  have hk5 : (3+r)+(3+s)-5 = 1+(r+s) := by omega
  have hB : (3+r)+(3+s)-1 = 5+(r+s) := by omega
  have hI : (3+r-1)*(3+s-1) = (2+r)*(2+s) := by congr 1 <;> omega
  have hJ : (3+r-3)*(3+s-3) = r*s := by congr 1 <;> omega
  have hexp : 2*((3+r)*(3+s)) = 14+4*(r+s)+(2+r)*(2+s)+r*s := by ring
  have hR : (3:ℝ) ≤ (↑(3+r):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hgeom : q^4 ≤ 24*boundary := by norm_num [q,boundary]
  have hn : q^14 < 3456*boundary^5 := by norm_num [q,boundary]
  have hpow := pow_le_pow_left₀ (show (0:ℝ) ≤ q^4 by positivity) hgeom (r+s)
  have hweighted : q^(2*((3+r)*(3+s))) <
      gridA (3+r) (3+s)*gridC (3+r) (3+s) * ((↑(3+r):ℝ)*boundary^((3+r)+(3+s)-1)) := by
    rw [hexp, pow_add, pow_add, pow_add, pow_mul q 4 (r+s), gridA, gridC,
      hk2, hk4, hk5, hI, hJ, hB]
    calc
      q^14*(q^4)^(r+s)*q^((2+r)*(2+s))*q^(r*s) <
          (3456*boundary^5)*(q^4)^(r+s)*q^((2+r)*(2+s))*q^(r*s) := by
            repeat' apply mul_lt_mul_of_pos_right
            all_goals first | exact hn | positivity
      _ ≤ (3456*boundary^5)*(24*boundary)^(r+s)*q^((2+r)*(2+s))*q^(r*s) := by gcongr
      _ = (2^(4+(r+s))*q^((2+r)*(2+s))) *
          (2*3^(2+(r+s))*4^(1+(r+s))*q^(r*s))*(3*boundary^(5+(r+s))) := by
          rw [pow_add (2:ℝ), pow_add (3:ℝ), pow_add (4:ℝ), pow_add boundary]
          rw [show (24:ℝ)*boundary = 2*3*4*boundary by ring]
          simp only [mul_pow]
          norm_num
          ring
      _ ≤ _ := by gcongr
  have hfactor : 0 < (↑(3+r):ℝ)*boundary^((3+r)+(3+s)-1) := by positivity
  apply lt_of_mul_lt_mul_right _ hfactor.le
  apply ht.trans (hweighted.trans_le _)
  apply mul_le_mul_of_nonneg_right _ hfactor.le
  apply mul_le_mul ha hc <;> first | exact (show 0 ≤ gridC (3+r) (3+s) by unfold gridC; positivity) | exact (show 0 ≤ gridA (3+r) (3+s) by unfold gridA; positivity).trans ha

/-- Scalar ladder comparison. -/
theorem ladder_product_from_bounds {s : ℕ} (hs : 2 ≤ s) {A C τ : ℝ}
    (ha : gridA 2 s ≤ A) (hc : ladderC s ≤ C) (ht : 12*τ^2 < 14^s) :
    τ^2 < A*C := by
  rcases Nat.exists_eq_add_of_le hs with ⟨k, rfl⟩
  have hA0 : 0 ≤ gridA 2 (2+k) := by unfold gridA; positivity
  have hC0 : 0 ≤ ladderC (2+k) := by unfold ladderC; positivity
  have hM := mul_le_mul ha hc hC0 (hA0.trans ha)
  have h₁ : 2+(2+k)-2 = 2+k := by omega
  have h₂ : 2+k-1 = 1+k := by omega
  have h₃ : 2+k-2 = k := by omega
  have hpow := pow_le_pow_left₀ (show (0:ℝ) ≤ 14 by norm_num)
    (show (14:ℝ) ≤ 6*q by norm_num [q]) k
  have hweight : (14:ℝ)^(2+k) < 12*(gridA 2 (2+k)*ladderC (2+k)) := by
    rw [pow_add (14:ℝ), gridA, ladderC, h₁, h₃, show 2-1 = 1 by decide, one_mul, h₂]
    calc
      (14:ℝ)^2*14^k ≤ 14^2*(6*q)^k := by gcongr
      _ < (96*q)*(6*q)^k := mul_lt_mul_of_pos_right (by norm_num [q]) (by positivity)
      _ = _ := by
        rw [pow_add (2:ℝ), pow_add q, show (6:ℝ)=2*3 by norm_num]
        simp only [mul_pow]
        norm_num
        ring
  have hFinal := ht.trans (hweight.trans_le (mul_le_mul_of_nonneg_left hM (by norm_num)))
  linarith

theorem grid_path_from_counts {n : ℕ} (hn : 1 < n) {A τ : ℝ}
    (ha : A = 2^(n-1)) (ht : τ = 1) : τ < A := by
  rw [ha, ht, ← pow_zero (2:ℝ)]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

noncomputable def weightA (i : Fin 5) : ℝ := if i = 0 then 10 else if i = 4 then 3 else 5/2
noncomputable def weightC (i : Fin 5) : ℝ := if i = 0 then 1 else if i = 4 then 3/8 else 9/20
def weightT (i : Fin 5) : ℝ := if i = 0 then 3 else 1

/-- The factor 10/9 follows from the three-spoke count estimates and the
five smaller product inequalities. See the manuscript for the graph counts. -/
theorem three_spoke_weighted {a c t : Fin 5 → ℝ} {A C T : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i)
    (hmw : ∀ i, (t i)^2 ≤ a i*c i)
    (hA : (∑ i, weightA i*a i) ≤ A)
    (hC : (∑ i, weightC i*c i) ≤ C)
    (hT : T = ∑ i, weightT i*t i) :
    (10/9:ℝ)*T^2 ≤ A*C := by
  have haw (i : Fin 5) : 0 ≤ weightA i := by fin_cases i <;> norm_num [weightA, Fin.ext_iff]
  have hcw (i : Fin 5) : 0 ≤ weightC i := by fin_cases i <;> norm_num [weightC, Fin.ext_iff]
  have htw (i : Fin 5) : 0 ≤ weightT i := by fin_cases i <;> norm_num [weightT, Fin.ext_iff]
  have hweights (i : Fin 5) :
      (10/9:ℝ)*weightT i^2 ≤ weightA i*weightC i := by
    fin_cases i <;> norm_num [weightA, weightC, weightT, Fin.ext_iff]
  have hw (i : Fin 5) :
    (Real.sqrt (10/9) * (weightT i*t i))^2 ≤ (weightA i*a i)*(weightC i*c i) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10/9), mul_pow, ← mul_assoc]
    calc
       _ ≤ (weightA i*weightC i)*(t i)^2 := mul_le_mul_of_nonneg_right (hweights i) (sq_nonneg _)
       _ ≤ (weightA i*weightC i)*(a i*c i) :=
          mul_le_mul_of_nonneg_left (hmw i) (mul_nonneg (haw i) (hcw i))
       _ = _ := by ring
  have hca := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (Finset.univ : Finset (Fin 5))
    (fun i _ => mul_nonneg (haw i) (ha i)) (fun i _ => mul_nonneg (hcw i) (hc i))
    (fun i _ => hw i)
  simp only [← Finset.mul_sum, ← hT, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10/9)] at hca
  exact hca.trans (mul_le_mul hA hC
    (Finset.sum_nonneg fun i _ => mul_nonneg (hcw i) (hc i))
    ((Finset.sum_nonneg fun i _ => mul_nonneg (haw i) (ha i)).trans hA))

/-- Direct scalar form of the three-spoke theorem, with the original
counting identities and inequalities of the paper as premises. -/
theorem three_spoke_from_counts {a c t : Fin 5 → ℝ} {A C T : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i)
    (hmw : ∀ i, (t i)^2 ≤ a i*c i)
    (hA : A = 32*a 0+2*(a 1+a 2+a 3)+a 4)
    (haPair : ∀ i : Fin 5, i ≠ 0 → i ≠ 4 → a i ≤ 4*a 0) (haStar : a 4 ≤ 8*a 0)
    (hC : C = c 4) (hcExt : 6*c 0 ≤ c 4) (hcPairs : c 1+c 2+c 3 ≤ c 4)
    (hT : T = 3*t 0+t 1+t 2+t 3+t 4) (hTpos : 0 < T) :
    (10/9:ℝ)*T^2 ≤ A*C ∧ T^2 < A*C := by
  have hwA : (∑ i, weightA i*a i) ≤ A := by
    simp only [Fin.sum_univ_succ]
    norm_num [weightA, Fin.ext_iff, hA]
    change 10*a 0+(5/2*a 1+(5/2*a 2+(5/2*a 3+3*a 4))) ≤ _
    have h₁ := haPair 1 (by decide) (by decide)
    have h₂ := haPair 2 (by decide) (by decide)
    have h₃ := haPair 3 (by decide) (by decide)
    linarith
  have hwC : (∑ i, weightC i*c i) ≤ C := by
    simp only [Fin.sum_univ_succ]
    norm_num [weightC, Fin.ext_iff, hC]
    change c 0+(9/20*c 1+(9/20*c 2+(9/20*c 3+3/8*c 4))) ≤ c 4
    linarith [hc 4]
  have hwT : T = ∑ i, weightT i*t i := by
    simp only [Fin.sum_univ_succ]
    norm_num [weightT, Fin.ext_iff, hT]
    change _ = 3*t 0+(t 1+(t 2+(t 3+t 4)))
    ring
  have h := three_spoke_weighted ha hc hmw hwA hwC hwT
  exact ⟨h, (show T^2 < (10/9:ℝ)*T^2 by nlinarith [sq_pos_of_pos hTpos]).trans_le h⟩

end MerinoWelsh

#print axioms MerinoWelsh.midpoint_certificates
#print axioms MerinoWelsh.orientation_factor
#print axioms MerinoWelsh.grid_acyclic_from_bounds
#print axioms MerinoWelsh.grid_product_from_bounds
#print axioms MerinoWelsh.ladder_product_from_bounds
#print axioms MerinoWelsh.grid_path_from_counts
#print axioms MerinoWelsh.three_spoke_weighted
#print axioms MerinoWelsh.three_spoke_from_counts

#print axioms MerinoWelsh.midpoint_cosine_bounds
#print axioms MerinoWelsh.grid_radical_bounds
#print axioms MerinoWelsh.mixed_spoke_directions

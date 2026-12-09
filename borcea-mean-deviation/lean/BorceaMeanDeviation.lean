import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

namespace BorceaMeanDeviation

private noncomputable def diskForm (w : ℂ) (R : ℝ) (v : ℂ) :=
  (‖w‖^2-R^2)*‖v‖^2 - 2*(w*v).re + 1

private theorem diskForm_eq (w : ℂ) (R : ℝ) (v : ℂ) :
    diskForm w R v = ‖w*v-1‖^2 - R^2*‖v‖^2 := by
  unfold diskForm
  rw [← Complex.normSq_eq_norm_sq (w*v-1), Complex.normSq_sub, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  simp
  ring

/-- The degree-two apolar disk lemma. -/
theorem quadratic_disk {w₁ w₂ u₁ u₂ : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (h₁ : ‖u₁‖ ≤ R) (h₂ : ‖u₂‖ ≤ R)
    (h : (w₁-u₁)*(w₂-u₂) + (w₁-u₂)*(w₂-u₁) = 0) :
    ‖w₁‖ ≤ R ∨ ‖w₂‖ ≤ R := by
  by_cases hw : ‖w₁‖ ≤ R
  · exact Or.inl hw
  push Not at hw
  right
  have hin (u : ℂ) (hu : ‖u‖ ≤ R) : w₁-u ≠ 0 := by
    intro he
    have := sub_eq_zero.mp he
    rw [← this] at hu
    exact (not_le_of_gt hw) hu
  let v (u : ℂ) := (w₁-u)⁻¹
  have vbound (u : ℂ) (hu : ‖u‖ ≤ R) : diskForm w₁ R (v u) ≤ 0 := by
    have he : w₁*v u - 1 = u*v u := by
      dsimp [v]
      field_simp [hin u hu]
      ring
    rw [diskForm_eq, he, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_right (show ‖u‖^2 ≤ R^2 by nlinarith [norm_nonneg u])
      (sq_nonneg ‖v u‖)]
  let z : ℂ := (v u₁ + v u₂)/2
  have hmid : diskForm w₁ R z ≤ 0 := by
    have hnorm : ‖z‖^2 ≤ (‖v u₁‖^2 + ‖v u₂‖^2)/2 := by
      dsimp [z]
      rw [norm_div]
      norm_num
      have ht := norm_add_le (v u₁) (v u₂)
      have ht2 : ‖v u₁+v u₂‖^2 ≤ (‖v u₁‖+‖v u₂‖)^2 := by
        gcongr
      nlinarith [sq_nonneg (‖v u₁‖-‖v u₂‖)]
    have hre : (w₁*z).re = ((w₁*v u₁).re+(w₁*v u₂).re)/2 := by
      dsimp [z]
      rw [← mul_div_assoc, mul_add, Complex.div_ofNat_re, Complex.add_re]
    have hn : 0 ≤ ‖w₁‖^2-R^2 := by nlinarith [norm_nonneg w₁]
    have hle := mul_le_mul_of_nonneg_left hnorm hn
    have ha := vbound u₁ h₁
    have hb := vbound u₂ h₂
    unfold diskForm at *
    rw [hre]
    linarith
  have hz : z ≠ 0 := by
    intro hz
    simp [hz, diskForm] at hmid
    linarith
  have hwz : (w₁-w₂)*z = 1 := by
    dsimp [z,v]
    field_simp [hin u₁ h₁, hin u₂ h₂]
    linear_combination -h
  have hrel : w₁*z-1 = w₂*z := by linear_combination hwz
  rw [diskForm_eq, hrel, norm_mul] at hmid
  have hp : 0 < ‖z‖^2 := by positivity
  have hs : ‖w₂‖^2 ≤ R^2 := by
    by_contra! hb
    nlinarith [mul_pos (sub_pos.mpr hb) hp]
  nlinarith [norm_nonneg w₂]

/-- Both auxiliary coefficient bounds, expressed using a real square root. -/
theorem coefficient_bound {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ‖((r:ℂ) - (Real.sqrt (r*s*(1+r+s)) : ℂ)*Complex.I) / ((r+s:ℝ):ℂ)‖ ≤ r := by
  have hd : 0 < r+s := by linarith
  have hq : 0 ≤ r*s*(1+r+s) := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, div_le_iff₀ hd,
    ← Real.sqrt_sq (show 0 ≤ r*(r+s) by positivity), Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  simp
  rw [← pow_two (Real.sqrt (r*s*(1+r+s))), Real.sq_sqrt hq]
  nlinarith only [mul_nonneg (show 0 ≤ r*(r+s)*(1+r+s) by positivity)
    (show 0 ≤ r-1 by linarith)]

/-- The weighted numerator has a root within the weighted distance
bound about every center. The same root can be chosen for all centers. -/
theorem weighted_quadratic_root (a b : ℂ) {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ w : ℂ, (1+(r:ℂ)+s)*w^2 - (((s:ℂ)+1)*a+((r:ℂ)+1)*b)*w+a*b = 0 ∧
      ∀ c : ℂ, (1+r+s)*‖w‖ ≤ ‖c‖+r*‖a-c‖+s*‖b-c‖ := by
  let d : ℝ := r+s
  let n : ℝ := 1+r+s
  let q : ℝ := Real.sqrt (r*s*(1+r+s))
  let A : ℂ := ((s:ℂ)+1)*a+((r:ℂ)+1)*b
  have hd : 0 < d := by dsimp [d]; linarith
  have hn : 0 < n := by dsimp [n]; linarith
  have hdc : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq : q^2 = r*s*n := Real.sq_sqrt (by positivity)
  have hqc : (q:ℂ)^2 = (r:ℂ)*(s:ℂ)*n := by exact_mod_cast hq
  let α (e : ℂ) := ((r:ℂ)-e*q*Complex.I)/(d:ℂ)
  let β (e : ℂ) := ((s:ℂ)+e*q*Complex.I)/(d:ℂ)
  let u (e : ℂ) := (α e*a+β e*b)/(n:ℂ)
  have hαβ (e : ℂ) : α e+β e=1 := by
    dsimp [α, β]
    rw [← add_div]
    apply (div_eq_iff hdc).2
    dsimp [d]
    push_cast
    ring
  have hc (x : ℝ) (e : ℂ) (he : e = 1 ∨ e = -1) :
      ‖((x:ℂ)+e*q*Complex.I)/(d:ℂ)‖ = ‖((x:ℂ)-(q:ℂ)*Complex.I)/(d:ℂ)‖ := by
    rcases he with he | he <;> rw [he] <;>
      simp [Complex.norm_def, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  have ha (e : ℂ) (he : e = 1 ∨ e = -1) : ‖α e‖ ≤ r := by
    dsimp only [α]
    rw [sub_eq_add_neg, ← neg_mul, ← neg_mul, hc r (-e)]
    · exact coefficient_bound hr hs
    · rcases he with he | he <;> simp [he]
  have hb (e : ℂ) (he : e = 1 ∨ e = -1) : ‖β e‖ ≤ s := by
    dsimp only [β]
    rw [hc s e he]
    simpa [d, q, add_comm s r, mul_comm s r, show 1+s+r=1+r+s by ring] using
      coefficient_bound hs hr
  have hu (e : ℂ) (he : e = 1 ∨ e = -1) (c : ℂ) :
      n*‖u e‖ ≤ ‖c‖+r*‖a-c‖+s*‖b-c‖ := by
    have hid : α e*a+β e*b = (c+α e*(a-c))+β e*(b-c) := by
      linear_combination c*(hαβ e)
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, mul_div_cancel₀ _ hn.ne', hid]
    calc
      _ ≤ ‖c+α e*(a-c)‖+‖β e*(b-c)‖ := norm_add_le _ _
      _ ≤ ‖c‖+r*‖a-c‖+s*‖b-c‖ := by
        have h₁ := norm_add_le c (α e*(a-c))
        rw [norm_mul] at h₁ ⊢
        have h₂ := mul_le_mul_of_nonneg_right (ha e he) (norm_nonneg (a-c))
        have h₃ := mul_le_mul_of_nonneg_right (hb e he) (norm_nonneg (b-c))
        linarith
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (A^2-4*(n:ℂ)*a*b) (n := 2) (by decide)
  let w₁ := (A+v)/(2*(n:ℂ))
  let w₂ := (A-v)/(2*(n:ℂ))
  have hsum : w₁+w₂=A/(n:ℂ) := by dsimp [w₁,w₂]; field_simp [hnc]; ring
  have hprod : w₁*w₂=a*b/(n:ℂ) := by
    dsimp [w₁,w₂]
    field_simp [hnc]
    linear_combination -hv
  have hdc' : (r:ℂ)+(s:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hnc' : (1:ℂ)+(r:ℂ)+(s:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hap : a*b - A/2*(u 1+u (-1))+(n:ℂ)*u 1*u (-1)=0 := by
    dsimp [u,α,β,A,d,n]
    push_cast
    have hqc' : (q:ℂ)^2 = (r:ℂ)*(s:ℂ)*(1+(r:ℂ)+(s:ℂ)) := by exact_mod_cast hq
    field_simp [hdc', hnc']
    ring_nf
    rw [Complex.I_sq, hqc']
    ring
  have hpair : (w₁-u 1)*(w₂-u (-1))+(w₁-u (-1))*(w₂-u 1)=0 := by
    have hh := hap
    field_simp [hnc] at hsum hprod
    linear_combination (norm := (field_simp [hnc]; ring_nf))
      (2/(n:ℂ))*hh + (2/(n:ℂ))*hprod - ((u 1+u (-1))/(n:ℂ))*hsum
  let R := max ‖u 1‖ ‖u (-1)‖
  have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_left _ _)
  have hroot (w : ℂ) (hw : w = w₁ ∨ w = w₂) (hle : ‖w‖ ≤ R) :
      (1+(r:ℂ)+s)*w^2 - (((s:ℂ)+1)*a+((r:ℂ)+1)*b)*w+a*b = 0 ∧
      ∀ c : ℂ, (1+r+s)*‖w‖ ≤ ‖c‖+r*‖a-c‖+s*‖b-c‖ := by
    constructor
    · have hz : (w-w₁)*(w-w₂)=0 := by rcases hw with hw | hw <;> simp [hw]
      rw [show 1+(r:ℂ)+s=(n:ℂ) by exact_mod_cast (show 1+r+s=n from rfl)]
      change (n:ℂ)*w^2-A*w+a*b=0
      linear_combination (norm := (field_simp [hnc]; ring_nf))
        (n:ℂ)*hz + (n:ℂ)*w*hsum - (n:ℂ)*hprod
    · intro c
      apply (mul_le_mul_of_nonneg_left hle hn.le).trans
      rw [mul_comm n R]
      apply (le_div_iff₀ hn).mp
      rw [max_le_iff]
      exact ⟨(le_div_iff₀ hn).mpr (by simpa [mul_comm] using hu 1 (Or.inl rfl) c),
        (le_div_iff₀ hn).mpr (by simpa [mul_comm] using hu (-1) (Or.inr rfl) c)⟩
  rcases quadratic_disk hR (le_max_left _ _) (le_max_right _ _) hpair with h | h
  · exact ⟨w₁,hroot w₁ (Or.inl rfl) h⟩
  · exact ⟨w₂,hroot w₂ (Or.inr rfl) h⟩

open Polynomial

private theorem three_derivative_at (u a b k w : ℂ) (r s : ℕ) :
    ((C k * (X-C u) * (X-C a)^(r+1) * (X-C b)^(s+1)).derivative).eval w =
      k*(w-a)^r*(w-b)^s *
        ((1+((r:ℂ)+1)+((s:ℂ)+1))*(w-u)^2 -
          ((((s:ℂ)+1)+1)*(a-u)+(((r:ℂ)+1)+1)*(b-u))*(w-u)+(a-u)*(b-u)) := by
  simp [derivative_mul, derivative_pow]
  simp only [pow_succ (w-a) r, pow_succ (w-b) s]
  ring

/-- The at-most-three-support critical point bound for a simple distinguished
root and two other roots of arbitrary positive multiplicities. -/
theorem three_support_factored (u a b k : ℂ) (r s : ℕ) :
    ∃ w : ℂ, ((C k * (X-C u) * (X-C a)^(r+1) * (X-C b)^(s+1)).derivative).eval w = 0 ∧
      ∀ c : ℂ, (1+((r:ℝ)+1)+((s:ℝ)+1))*‖w-u‖ ≤
        ‖u-c‖+((r:ℝ)+1)*‖a-c‖+((s:ℝ)+1)*‖b-c‖ := by
  obtain ⟨z,hz,hbound⟩ :=
    weighted_quadratic_root (a-u) (b-u)
      (show 1 ≤ (r:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) r])
      (show 1 ≤ (s:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) s])
  refine ⟨z+u,?_,?_⟩
  · have hsimp : z+u-u = z := by ring
    rw [three_derivative_at, hsimp]
    push_cast at hz
    rw [hz,mul_zero]
  · intro c
    have h := hbound (c-u)
    rw [show a-u-(c-u)=a-c by ring,show b-u-(c-u)=b-c by ring, ← norm_sub_rev u c] at h
    simpa using h

private theorem two_derivative_at (u b k w : ℂ) (s : ℕ) :
    ((C k * (X-C u) * (X-C b)^(s+1)).derivative).eval w =
      k*(w-b)^s * (((s:ℂ)+2)*(w-u)-(b-u)) := by
  simp [derivative_mul, derivative_pow]
  rw [pow_succ (w-b) s]
  ring

/-- The corresponding estimate for a simple distinguished root and one other root. -/
theorem two_support_factored (u b k : ℂ) (s : ℕ) :
    ∃ w : ℂ, ((C k * (X-C u) * (X-C b)^(s+1)).derivative).eval w = 0 ∧
      ∀ c : ℂ, ((s:ℝ)+2)*‖w-u‖ ≤ ‖u-c‖+((s:ℝ)+1)*‖b-c‖ := by
  have hn : 0 < (s:ℝ)+2 := by positivity
  have hnc : (s:ℂ)+2 ≠ 0 := by exact_mod_cast hn.ne'
  let w := u + (b-u)/((s:ℂ)+2)
  have hw : w-u=(b-u)/((s:ℂ)+2) := by dsimp [w]; ring
  refine ⟨w,?_,?_⟩
  · rw [two_derivative_at, hw]
    field_simp
    ring
  · intro c
    have hN : ‖(s:ℂ)+2‖=(s:ℝ)+2 := by
      rw [← Complex.ofReal_natCast s, ← show ((2:ℝ):ℂ)=2 by norm_num,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
    rw [hw,norm_div,hN,mul_div_cancel₀ _ hn.ne']
    have ht := norm_add_le (b-c) (c-u)
    rw [show b-c+(c-u)=b-u by ring, norm_sub_rev c u] at ht
    nlinarith [norm_nonneg (b-c), mul_nonneg (show 0 ≤ (s:ℝ) by positivity) (norm_nonneg (b-c))]

/-- A multiple zero is already a critical point. -/
theorem multiple_root_critical (P : ℂ[X]) (u : ℂ) (r : ℕ) :
    ((X-C u)^(r+2)*P).derivative.eval u = 0 := by
  simp [derivative_mul, derivative_pow, pow_succ]

open scoped BigOperators

/-- The total distance to the roots with their actual multiplicities. -/
noncomputable def rootDistanceSum (P : ℂ[X]) (c : ℂ) : ℝ :=
  ∑ z ∈ P.roots.toFinset, (P.roots.count z : ℝ) * ‖z-c‖

/-- For an arbitrary complex polynomial with at most three distinct roots
and degree at least two, every root admits one critical point within the
mean distance to the roots about every center. -/
theorem mean_deviation_at_most_three (P : ℂ[X]) (hn : 2 ≤ P.natDegree)
    (hs : P.roots.toFinset.card ≤ 3) {u : ℂ} (hu : P.IsRoot u) :
    ∃ w : ℂ, P.derivative.IsRoot w ∧
      ∀ c : ℂ, (P.natDegree : ℝ) * ‖w-u‖ ≤ rootDistanceSum P c := by
  classical
  have hp : P ≠ 0 := by intro hp; simp [hp] at hn
  have hum : u ∈ P.roots := (mem_roots hp).2 hu
  have huc : 0 < P.roots.count u := Multiset.count_pos.mpr hum
  by_cases hm : 2 ≤ P.roots.count u
  · have hd : (X-C u)^P.roots.count u ∣ P := by
      rw [count_roots]
      exact P.pow_rootMultiplicity_dvd u
    obtain ⟨Q,hQ⟩ := hd
    have hk : P.roots.count u = P.roots.count u - 2 + 2 := by omega
    refine ⟨u,?_,?_⟩
    · change P.derivative.eval u = 0
      rw [hQ]
      rw [hk]
      exact multiple_root_critical Q u _
    · intro c
      simp only [sub_self,norm_zero,mul_zero]
      exact Finset.sum_nonneg (fun z _ => by positivity)
  have hm1 : P.roots.count u = 1 := by omega
  let A := P.roots.toFinset.erase u
  have huF : u ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr hum
  have hAu : u ∉ A := Finset.notMem_erase _ _
  have hA : insert u A = P.roots.toFinset := Finset.insert_erase huF
  have hcardA : A.card ≤ 2 := by
    rw [← hA,Finset.card_insert_of_notMem hAu] at hs
    omega
  have hdeg : P.natDegree = 1 + ∑ z ∈ A, P.roots.count z := by
    rw [← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.toFinset_sum_count_eq,
      ← hA, Finset.sum_insert hAu,hm1]
  have hfac :
      P = C P.leadingCoeff * (X-C u) * ∏ z ∈ A, (X-C z)^P.roots.count z := by
    have hh := C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := P) IsAlgClosed.card_roots_eq_natDegree
    rw [Finset.prod_multiset_map_count,← hA,Finset.prod_insert hAu,hm1,pow_one] at hh
    rw [← mul_assoc] at hh
    exact hh.symm
  have hdist (c : ℂ) :
      rootDistanceSum P c = ‖u-c‖ + ∑ z ∈ A, (P.roots.count z : ℝ) * ‖z-c‖ := by
    unfold rootDistanceSum
    rw [← hA,Finset.sum_insert hAu,hm1]
    simp
  have hmem (z : ℂ) (hz : z ∈ A) : 0 < P.roots.count z :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hz))
  have hnA : A.card ≠ 0 := by
    intro h
    have ha := Finset.card_eq_zero.mp h
    simp [ha] at hdeg
    omega
  by_cases hOne : A.card = 1
  · obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hOne
    have hb0 := hmem b (by rw [hb]; exact Finset.mem_singleton_self _)
    obtain ⟨s,hsb⟩ : ∃ s, P.roots.count b = s+1 := ⟨P.roots.count b-1, by omega⟩
    rw [hb,Finset.prod_singleton,hsb] at hfac
    obtain ⟨w,hw,hbound⟩ := two_support_factored u b P.leadingCoeff s
    refine ⟨w,?_,?_⟩
    · change P.derivative.eval w = 0
      nth_rw 1 [hfac]
      exact hw
    · intro c
      rw [hdeg, hdist, hb, Finset.sum_singleton, Finset.sum_singleton, hsb]
      push_cast
      linarith [hbound c]
  · have hTwo : A.card = 2 := by omega
    obtain ⟨a,b,hab,hAB⟩ := Finset.card_eq_two.mp hTwo
    have ha0 := hmem a (by rw [hAB]; simp)
    have hb0 := hmem b (by rw [hAB]; simp)
    obtain ⟨r,har⟩ : ∃ r, P.roots.count a = r+1 := ⟨P.roots.count a-1, by omega⟩
    obtain ⟨s,hsb⟩ : ∃ s, P.roots.count b = s+1 := ⟨P.roots.count b-1, by omega⟩
    rw [hAB,Finset.prod_pair hab,har,hsb,← mul_assoc] at hfac
    obtain ⟨w,hw,hbound⟩ := three_support_factored u a b P.leadingCoeff r s
    refine ⟨w,?_,?_⟩
    · change P.derivative.eval w = 0
      nth_rw 1 [hfac]
      exact hw
    · intro c
      rw [hdeg, hdist, hAB, Finset.sum_pair hab, Finset.sum_pair hab, har, hsb]
      push_cast
      linarith [hbound c]

/-- The deviation as an infimum over all possible centers. -/
noncomputable def meanDeviation (P : ℂ[X]) : ℝ :=
  sInf (Set.range fun c => rootDistanceSum P c / (P.natDegree : ℝ))

theorem mean_deviation_conjecture_three_support (P : ℂ[X]) (hn : 2 ≤ P.natDegree)
    (hs : P.roots.toFinset.card ≤ 3) {u : ℂ} (hu : P.IsRoot u) :
    ∃ w : ℂ, P.derivative.IsRoot w ∧ ‖w-u‖ ≤ meanDeviation P := by
  obtain ⟨w,hw,hb⟩ := mean_deviation_at_most_three P hn hs hu
  refine ⟨w,hw,?_⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨c,rfl⟩
  have hn' : 0 < (P.natDegree : ℝ) := by exact_mod_cast (show 0 < P.natDegree by omega)
  exact (le_div_iff₀ hn').2 (by simpa [mul_comm] using hb c)

end BorceaMeanDeviation

#print axioms BorceaMeanDeviation.quadratic_disk
#print axioms BorceaMeanDeviation.coefficient_bound

#print axioms BorceaMeanDeviation.weighted_quadratic_root
#print axioms BorceaMeanDeviation.three_support_factored
#print axioms BorceaMeanDeviation.two_support_factored
#print axioms BorceaMeanDeviation.multiple_root_critical
#print axioms BorceaMeanDeviation.mean_deviation_at_most_three
#print axioms BorceaMeanDeviation.mean_deviation_conjecture_three_support

import ColinDeVerdiereGraphs

/-! Equilibrium stresses from symmetric matrices annihilating homogeneous
coordinates. The dimension bound applies to all placements. -/

open scoped BigOperators Matrix
open Matrix

noncomputable section
namespace ColinDeVerdiere

variable {V : Type} [Fintype V] {k : ℕ}

def StressSpace (G : SimpleGraph V) (p : V → Fin k → ℝ) :
    Submodule ℝ (Sym2 V → ℝ) where
  carrier := {w | (∀ e, e ∉ G.edgeSet → w e = 0) ∧
    ∀ v i, ∑ u : V, w s(v, u) * (p v i - p u i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    rcases ha with ⟨ha₁, ha₂⟩
    rcases hb with ⟨hb₁, hb₂⟩
    refine ⟨fun e he => by simp [ha₁ e he, hb₁ e he], ?_⟩
    intro v i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha₂, hb₂, add_zero]
  smul_mem' := by
    intro a b hb
    rcases hb with ⟨hb₁, hb₂⟩
    refine ⟨fun e he => by simp [hb₁ e he], ?_⟩
    intro v i
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hb₂, mul_zero]

def stressDim (G : SimpleGraph V) (p : V → Fin k → ℝ) : ℕ :=
  Module.finrank ℝ (StressSpace G p)

def GenericStressFree (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsOpen {p : V → Fin k → ℝ | StressSpace G p = ⊥} ∧
  Dense {p : V → Fin k → ℝ | StressSpace G p = ⊥}

private def homogeneous (p : V → Fin k → ℝ) : Matrix (Option (Fin k)) V ℝ
  | none, _ => 1
  | some i, u => p u i

private def stressRead (G : SimpleGraph V) : Matrix V V ℝ →ₗ[ℝ] (Sym2 V → ℝ) := by
  classical
  exact {
    toFun := fun X e => if e ∈ G.edgeSet then pairEval e X else 0
    map_add' := fun X Y => by
      funext e
      by_cases he : e ∈ G.edgeSet <;> simp [he]
    map_smul' := fun a X => by
      funext e
      by_cases he : e ∈ G.edgeSet <;> simp [he] }

private theorem stressRead_mem {G : SimpleGraph V} {p : V → Fin k → ℝ}
    {X : Matrix V V ℝ} (hs : X.IsSymm) (hAX : homogeneous p * X = 0)
    (hn : readEdges Gᶜ X = 0) :
    stressRead G X ∈ StressSpace G p := by
  classical
  refine ⟨fun e he => by simp [stressRead, he], ?_⟩
  intro v i
  have hsum : ∑ u : V, X v u = 0 := by
    have h := congrFun (congrFun hAX none) v
    simpa [Matrix.mul_apply, homogeneous, hs.apply] using h
  have hweighted : ∑ u : V, X v u * p u i = 0 := by
    have h := congrFun (congrFun hAX (some i)) v
    simpa only [Matrix.mul_apply, homogeneous, Matrix.zero_apply, mul_comm (p _ _),
      show ∀ u : V, X u v = X v u from fun u => hs.apply v u] using h
  calc
    _ = ∑ u : V, X v u * (p v i - p u i) := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hvu : G.Adj v u
      · have he : s(v, u) ∈ G.edgeSet := hvu
        simp [stressRead, he, pairEval_mk _ hs]
      · by_cases hne : v = u
        · subst u
          simp
        · have he : s(v, u) ∈ Gᶜ.edgeSet := ⟨hne, hvu⟩
          have hz := congrFun hn (⟨s(v, u), he⟩ : Gᶜ.edgeSet)
          change pairEval s(v, u) X = 0 at hz
          rw [pairEval_mk _ hs] at hz
          have he' : s(v, u) ∉ G.edgeSet := hvu
          simp [stressRead, he', hz]
    _ = (∑ u : V, X v u) * p v i - ∑ u : V, X v u * p u i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = 0 := by rw [hsum, hweighted, zero_mul, sub_zero]

private theorem eq_zero_of_stressRead_eq_zero {G : SimpleGraph V} {p : V → Fin k → ℝ}
    {X : Matrix V V ℝ} (hs : X.IsSymm) (hAX : homogeneous p * X = 0)
    (hn : readEdges Gᶜ X = 0) (he : stressRead G X = 0) : X = 0 := by
  classical
  have hOff (v u : V) (hne : v ≠ u) : X v u = 0 := by
    by_cases hvu : G.Adj v u
    · have hm : s(v, u) ∈ G.edgeSet := hvu
      simpa [stressRead, hm, pairEval_mk _ hs] using congrFun he s(v, u)
    · have hm : s(v, u) ∈ Gᶜ.edgeSet := ⟨hne, hvu⟩
      have hz := congrFun hn (⟨s(v, u), hm⟩ : Gᶜ.edgeSet)
      change pairEval s(v, u) X = 0 at hz
      rwa [pairEval_mk _ hs] at hz
  ext v u
  change X v u = 0
  by_cases hne : v = u
  · subst u
    have h := congrFun (congrFun hAX none) v
    have hsum : ∑ u : V, X u v = 0 := by simpa [Matrix.mul_apply, homogeneous] using h
    rw [Finset.sum_eq_single v (fun u _ hu => hOff u v hu) (by simp)] at hsum
    exact hsum
  · exact hOff v u hne

/-- A dimension form of the equilibrium estimate, valid even without a
full-affine-span hypothesis. -/
theorem stress_dimension (G : SimpleGraph V) (p : V → Fin k → ℝ) :
    (Fintype.card V - (k + 1) + 1).choose 2 ≤ stressDim G p + edgeCount Gᶜ := by
  classical
  let := Fintype.ofFinite Gᶜ.edgeSet
  let A := homogeneous p
  obtain ⟨T, hT, hsymm⟩ := exists_symmetric_sandwich A
  let C := (readEdges Gᶜ).comp T
  let f : C.ker →ₗ[ℝ] StressSpace G p :=
    ((stressRead G).comp (T.comp C.ker.subtype)).codRestrict _ fun z =>
      stressRead_mem (hsymm z.val).1 (hsymm z.val).2 z.property
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    apply Subtype.ext
    change z.val = 0
    apply hT
    rw [map_zero]
    exact eq_zero_of_stressRead_eq_zero (hsymm z.val).1 (hsymm z.val).2 z.property
      (congrArg Subtype.val (show f z = 0 from hz))
  have hrange : Module.finrank ℝ C.range ≤ edgeCount Gᶜ := by
    simpa [edgeCount, Nat.card_eq_fintype_card, Module.finrank_fintype_fun_eq_card] using
      Submodule.finrank_le C.range
  have hker : Module.finrank ℝ C.ker ≤ stressDim G p :=
    LinearMap.finrank_le_finrank_of_injective hf
  have hd := C.finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin] at hd
  have rankLe : Module.finrank ℝ A.mulVecLin.range ≤ k + 1 := by
    simpa [Module.finrank_fintype_fun_eq_card, Nat.add_comm] using
      Submodule.finrank_le A.mulVecLin.range
  have hA : Module.finrank ℝ A.mulVecLin.range + corank A = Fintype.card V := by
    simpa [corank, Module.finrank_fintype_fun_eq_card] using A.mulVecLin.finrank_range_add_finrank_ker
  have hchoose : (Fintype.card V - (k + 1) + 1).choose 2 ≤ (corank A + 1).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  exact hchoose.trans (by omega)

theorem stress_dimension_real (G : SimpleGraph V) (p : V → Fin k → ℝ)
    (hk : k + 1 ≤ Fintype.card V) :
    (edgeCount G : ℝ) - ((k : ℝ) * Fintype.card V - ((k + 1).choose 2 : ℝ))
      ≤ stressDim G p := by
  have h := stress_dimension G p
  have hdiff : Fintype.card V - (k + 1) + 1 = Fintype.card V - k := by omega
  rw [hdiff] at h
  have he := edgeCount_compl_add G
  have hR : ((Fintype.card V - k).choose 2 : ℝ) ≤
      (stressDim G p : ℝ) + edgeCount Gᶜ := by exact_mod_cast h
  have heR : (edgeCount Gᶜ : ℝ) + edgeCount G = ((Fintype.card V).choose 2 : ℝ) := by
    exact_mod_cast he
  simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one] at hR heR ⊢
  rw [Nat.cast_sub (by omega : k ≤ Fintype.card V)] at hR
  linarith [show ((Fintype.card V : ℝ) - k) * ((Fintype.card V : ℝ) - k - 1) / 2 +
      (k : ℝ) * Fintype.card V - ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 =
      (Fintype.card V : ℝ) * (Fintype.card V - 1) / 2 by ring]

end ColinDeVerdiere

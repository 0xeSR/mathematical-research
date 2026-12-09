import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! The Strong Arnold Property and the dimension estimate for ordinary μ. -/

open scoped BigOperators Matrix
open Matrix

noncomputable section
namespace ColinDeVerdiere

variable {V W : Type} [Fintype V] [Fintype W]

def corank (A : Matrix W V ℝ) : ℕ :=
  Module.finrank ℝ A.mulVecLin.ker

def StrongArnold (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop :=
  ∀ X : Matrix V V ℝ, X.IsSymm → A * X = 0 →
    (∀ v, X v v = 0) → (∀ v u, G.Adj v u → X v u = 0) → X = 0

def Admissible (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop := by
  classical
  exact ∃ h : A.IsHermitian,
    Fintype.card {i // h.eigenvalues i < 0} = 1 ∧
    (∀ v u, G.Adj v u → A v u < 0) ∧
    (∀ v u, v ≠ u → ¬ G.Adj v u → A v u = 0) ∧
    StrongArnold G A

/-- The whole-matrix convention, with value zero if there are no admissible matrices. -/
def mu (G : SimpleGraph V) : ℕ :=
  sSup {r : ℕ | ∃ A : Matrix V V ℝ, Admissible G A ∧ corank A = r}

def edgeCount (G : SimpleGraph V) : ℕ :=
  Nat.card G.edgeSet

def symmetricMatrix (ι : Type) : (Sym2 ι → ℝ) →ₗ[ℝ] Matrix ι ι ℝ where
  toFun z i j := z s(i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem symmetricMatrix_isSymm {ι : Type} (z : Sym2 ι → ℝ) :
    (symmetricMatrix ι z).IsSymm := by
  ext i j
  change z s(j, i) = z s(i, j)
  rw [Sym2.eq_swap]

theorem symmetricMatrix_injective (ι : Type) : Function.Injective (symmetricMatrix ι) := by
  intro a b h
  funext e
  induction e using Sym2.ind with
  | h i j => exact congrFun (congrFun h i) j

omit [Fintype W] in
/-- The sandwich map embeds symmetric forms on the kernel in symmetric matrices
annihilated by the original matrix. -/
theorem exists_symmetric_sandwich (A : Matrix W V ℝ) :
    ∃ T : (Sym2 (Fin (corank A)) → ℝ) →ₗ[ℝ] Matrix V V ℝ,
      Function.Injective T ∧ ∀ z, (T z).IsSymm ∧ A * T z = 0 := by
  classical
  let ι := Fin (corank A)
  let b : Module.Basis ι ℝ A.mulVecLin.ker := Module.finBasis ℝ A.mulVecLin.ker
  let u : (ι → ℝ) →ₗ[ℝ] (V → ℝ) := A.mulVecLin.ker.subtype.comp b.equivFun.symm.toLinearMap
  have hu : Function.Injective u := Subtype.val_injective.comp b.equivFun.symm.injective
  obtain ⟨l, hl⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  let U : Matrix V ι ℝ := LinearMap.toMatrix' u
  let L : Matrix ι V ℝ := LinearMap.toMatrix' l
  have hLU : L * U = 1 := by
    rw [show L = LinearMap.toMatrix' l from rfl, show U = LinearMap.toMatrix' u from rfl,
      ← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]
  have hAU : A * U = 0 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, map_zero, show U = LinearMap.toMatrix' u from rfl,
      Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    change A.mulVecLin (u x) = 0
    exact (b.equivFun.symm x).property
  let T := ((mulRightLinearMap V ℝ Uᵀ).comp (mulLeftLinearMap ι ℝ U)).comp
    (symmetricMatrix ι)
  have hT (z) : T z = U * symmetricMatrix ι z * Uᵀ := rfl
  refine ⟨T, ?_, ?_⟩
  · intro z z' hz
    apply symmetricMatrix_injective ι
    have hback (w) : L * T w * Lᵀ = symmetricMatrix ι w := by
      calc
        _ = (L * U) * symmetricMatrix ι w * (L * U)ᵀ := by
          rw [hT, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
        _ = _ := by simp [hLU]
    rw [← hback z, ← hback z', hz]
  · intro z
    constructor
    · change (T z)ᵀ = T z
      rw [hT, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (symmetricMatrix_isSymm z).eq, Matrix.mul_assoc]
    · rw [hT, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A, hAU, Matrix.zero_mul, Matrix.zero_mul]

/-- Indexing through an unordered pair, evaluated on a symmetric matrix. -/
def pairEval (e : Sym2 V) : Matrix V V ℝ →ₗ[ℝ] ℝ where
  toFun X := X (Quot.out e).1 (Quot.out e).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype V] in
theorem pairEval_mk (X : Matrix V V ℝ) (hX : X.IsSymm) (i j : V) :
    pairEval s(i, j) X = X i j := by
  let p : V × V := Quot.out (s(i, j) : Sym2 V)
  have h : s(p.1, p.2) = s(i, j) := Quot.out_eq (s(i, j) : Sym2 V)
  change X p.1 p.2 = X i j
  rcases (Sym2.mk_eq_mk_iff (p := p) (q := (i, j))).mp h with hp | hp
  · rw [hp]
  · rw [hp]
    exact hX.apply _ _

def readEdges (G : SimpleGraph V) : Matrix V V ℝ →ₗ[ℝ] (G.edgeSet → ℝ) where
  toFun X e := pairEval e.val X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def readDiagonal : Matrix V V ℝ →ₗ[ℝ] (V → ℝ) where
  toFun X v := X v v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem arnold_dimension (G : SimpleGraph V) (A : Matrix V V ℝ)
    (h : StrongArnold G A) :
    (corank A + 1).choose 2 ≤ Fintype.card V + edgeCount G := by
  classical
  let := Fintype.ofFinite G.edgeSet
  obtain ⟨T, hT, hproperties⟩ := exists_symmetric_sandwich A
  let f := (readDiagonal.prod (readEdges G)).comp T
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hz' : f z = 0 := hz
    obtain ⟨hs, ha⟩ := hproperties z
    apply hT
    rw [map_zero]
    apply h (T z) hs ha
    · intro v
      exact congrFun (congrArg Prod.fst hz') v
    · intro v u hvu
      have he := congrFun (congrArg Prod.snd hz') (⟨s(v, u), hvu⟩ : G.edgeSet)
      change pairEval s(v, u) (T z) = 0 at he
      rwa [pairEval_mk _ hs] at he
  have hd := LinearMap.finrank_le_finrank_of_injective hf
  simpa [f, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Sym2.card,
    edgeCount, Nat.card_eq_fintype_card] using hd

theorem mu_dimension (G : SimpleGraph V) : (mu G + 1).choose 2 ≤
    Fintype.card V + edgeCount G := by
  classical
  let values : Set ℕ := {r | ∃ A : Matrix V V ℝ, Admissible G A ∧ corank A = r}
  change (sSup values + 1).choose 2 ≤ _
  by_cases hv : values.Nonempty
  · have hb : BddAbove values := by
      refine ⟨Fintype.card V, ?_⟩
      rintro _ ⟨A, _, rfl⟩
      simpa [corank, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le A.mulVecLin.ker
    obtain ⟨A, hA, hr⟩ := Nat.sSup_mem hv hb
    rw [← hr]
    exact arnold_dimension G A hA.choose_spec.2.2.2
  · have he : values = ∅ := Set.not_nonempty_iff_eq_empty.mp hv
    simp [he]

end ColinDeVerdiere

import ColinDeVerdiereMatrix
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

noncomputable section
namespace ColinDeVerdiere

variable {V : Type} [Fintype V]

def Hole (G : SimpleGraph V) (v u : V) : Prop := v ≠ u ∧ ¬ G.Adj v u

def EdgeMatching (G : SimpleGraph V) (M : Finset (Finset V)) : Prop :=
  (∀ e ∈ M, e.card = 2 ∧ G.IsClique (e : Set V)) ∧
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

def BaseProperties (G : SimpleGraph V) (a β : ℝ) : Prop := by
  classical
  exact
    (∀ (M : Finset (Finset V)) (color : Finset V → ℕ), EdgeMatching G M →
      (Fintype.card V : ℝ) / 20 ≤ M.card →
      (∀ i, ((M.filter fun e => color e = i).card : ℝ) ≤ a * Fintype.card V) →
      ∃ e ∈ M, ∃ f ∈ M, color e ≠ color f ∧ ∀ v ∈ e, ∀ u ∈ f, Hole G v u) ∧
    (∀ (M : Finset (Finset V)) (S : Finset V), EdgeMatching G M →
      β * Fintype.card V ≤ (M.card : ℝ) → β * Fintype.card V ≤ (S.card : ℝ) →
      ∃ e ∈ M, ∃ v ∈ S, ∀ u ∈ e, Hole G u v) ∧
    (∀ (S T : Finset V), β * Fintype.card V ≤ (S.card : ℝ) →
      β * Fintype.card V ≤ (T.card : ℝ) →
      ∃ v ∈ S, ∃ u ∈ T, Hole G v u)

private theorem BaseProperties.mono_class_bound {G : SimpleGraph V} {a a' β : ℝ}
    (h : BaseProperties G a β) (hle : a' ≤ a) : BaseProperties G a' β := by
  refine ⟨?_, h.2⟩
  intro M color hM hcard hclasses
  exact h.1 M color hM hcard fun i =>
    (hclasses i).trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

def cliqueBlowup (G : SimpleGraph V) (s : ℕ) : SimpleGraph (V × Fin s) where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm := by
    constructor
    intro x y h
    exact h.elim (fun h' => Or.inl h'.symm) (fun h' => Or.inr ⟨h'.1.symm, h'.2.symm⟩)
  loopless := ⟨fun x h => h.elim (fun h' => G.irrefl h') fun h' => h'.2 rfl⟩

theorem cliqueBlowup_indepNum_le (G : SimpleGraph V) (s : ℕ) :
    (cliqueBlowup G s).indepNum ≤ G.indepNum := by
  classical
  obtain ⟨S, hS⟩ := (cliqueBlowup G s).exists_isNIndepSet_indepNum
  have hproj : Set.InjOn Prod.fst (S : Set (V × Fin s)) := by
    intro x hx y hy heq
    by_contra hn
    have hne : x.2 ≠ y.2 := fun h => hn (Prod.ext heq h)
    exact hS.isIndepSet hx hy hn (Or.inr ⟨heq, hne⟩)
  have hi : G.IsIndepSet (S.image Prod.fst : Set V) := by
    intro v hv u hu hn ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    exact hS.isIndepSet hx hy (fun he => hn (congrArg Prod.fst he)) (Or.inl ha)
  rw [← hS.card_eq, ← Finset.card_image_iff.mpr hproj]
  exact hi.card_le_indepNum

theorem cliqueBlowup_cliqueNum_le (G : SimpleGraph V) (s : ℕ) :
    (cliqueBlowup G s).cliqueNum ≤ G.cliqueNum * s := by
  classical
  obtain ⟨S, hS⟩ := (cliqueBlowup G s).exists_isNClique_cliqueNum
  let P := S.image Prod.fst
  have hc : G.IsClique (P : Set V) := by
    intro v hv u hu hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    exact (hS.isClique hx hy (fun he => hn (congrArg Prod.fst he))).resolve_right
      fun he => hn he.1
  calc
    _ = S.card := hS.card_eq.symm
    _ ≤ (P ×ˢ (Finset.univ : Finset (Fin s))).card := by
      apply Finset.card_le_card
      exact fun x hx => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩
    _ = P.card * s := by simp
    _ ≤ _ := Nat.mul_le_mul_right s hc.card_le_cliqueNum

theorem cliqueNum_lt_of_baseProperties {G : SimpleGraph V} {a β : ℝ}
    (h : BaseProperties G a β) : (G.cliqueNum : ℝ) < β * Fintype.card V := by
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  by_contra! hbig
  rw [← hS.card_eq] at hbig
  obtain ⟨v, hv, u, hu, hne, hn⟩ := h.2.2 S S hbig hbig
  exact hn (hS.isClique hv hu hne)

/-- The base graph existence statement in Theorem 1.2 of the source. -/
def SourceBaseGraphs : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ β : ℝ, 0 < β → ∀ L : ℕ,
    ∃ m : ℕ, L ≤ m ∧ ∃ H : SimpleGraph (Fin m), H.indepNum ≤ 2 ∧ BaseProperties H a β

/-- The rank assertion in Theorem 3.1 of the source. The graph is fixed before
the eventual threshold for its clique blow-ups is chosen. -/
def SourceMatrixObstruction : Prop := by
  classical
  exact ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ m₀ : ℕ,
    ∀ β : ℝ, 0 < β → β ≤ β₀ → ∀ m : ℕ, m₀ ≤ m →
    ∀ H : SimpleGraph (Fin m), BaseProperties H a β → ∃ s₀ : ℕ,
      ∀ s : ℕ, s₀ ≤ s → ∀ A : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ,
      (∃ h : A.IsHermitian, Fintype.card {i // h.eigenvalues i < 0} = 1) →
      (∀ v u, (cliqueBlowup H s).Adj v u → A v u < 0) →
      (∀ v u, v ≠ u → ¬ (cliqueBlowup H s).Adj v u → A v u = 0) →
      (m * s : ℕ) / (2 : ℝ) + 1 < (A.rank : ℝ)

theorem extracted_family (hbase : SourceBaseGraphs) (hmatrix : SourceMatrixObstruction) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₀ → ∀ L : ℕ,
      ∃ (m s : ℕ), L ≤ m * s ∧ 4 ≤ m * s ∧ Even (m * s) ∧
      ∃ G : SimpleGraph (Fin m × Fin s), G.indepNum ≤ 2 ∧
        (G.cliqueNum : ℝ) < β * (m * s : ℕ) ∧
        (mu G : ℝ) + 1 < (m * s : ℕ) / (2 : ℝ) := by
  obtain ⟨a₀, ha₀, hb⟩ := hbase
  let a := min a₀ 1
  obtain ⟨β₀, hβ₀, m₀, hm⟩ := hmatrix a (lt_min ha₀ zero_lt_one) (min_le_right _ _)
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ hβle L
  obtain ⟨m, hmL, H, hHi, hHp⟩ := hb β hβ (max m₀ 1)
  have hm₀ : m₀ ≤ m := (le_max_left _ _).trans hmL
  have hmpos : 1 ≤ m := (le_max_right _ _).trans hmL
  have hHp' := hHp.mono_class_bound (min_le_left a₀ 1)
  obtain ⟨s₀, hs₀⟩ := hm β hβ hβle m hm₀ H hHp'
  let q := max (max L 4) s₀
  let s := 2 * q
  have hqs : q ≤ s := by unfold s; omega
  have hsm : s ≤ m * s := by simpa using Nat.mul_le_mul_right s hmpos
  have hLm : L ≤ m * s := (le_max_left L 4).trans ((le_max_left _ _).trans (hqs.trans hsm))
  have h4 : 4 ≤ m * s := (le_max_right L 4).trans ((le_max_left _ _).trans (hqs.trans hsm))
  have hspos : 0 < s := by
    have := (le_max_right L 4).trans (le_max_left (max L 4) s₀)
    omega
  let G := cliqueBlowup H s
  refine ⟨m, s, hLm, h4, ⟨m * q, by simp [s, two_mul, Nat.mul_add]⟩, G,
    (cliqueBlowup_indepNum_le H s).trans hHi, ?_, ?_⟩
  · have hcl : (G.cliqueNum : ℝ) ≤ (H.cliqueNum : ℝ) * s := by
      exact_mod_cast cliqueBlowup_cliqueNum_le H s
    have hlt := cliqueNum_lt_of_baseProperties hHp
    simp only [Fintype.card_fin] at hlt
    push_cast
    simpa [mul_assoc] using hcl.trans_lt (mul_lt_mul_of_pos_right hlt (by exact_mod_cast hspos))
  · classical
    let vals : Set ℕ := {r | ∃ A : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ,
      Admissible G A ∧ corank A = r}
    change (↑(sSup vals) : ℝ) + 1 < _
    by_cases hv : vals.Nonempty
    · have hbound : BddAbove vals := by
        refine ⟨Fintype.card (Fin m × Fin s), ?_⟩
        rintro _ ⟨A, _, rfl⟩
        simpa [corank, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le A.mulVecLin.ker
      obtain ⟨A, ⟨hA, hneg, he, hn, _⟩, hr⟩ := Nat.sSup_mem hv hbound
      have hL := hs₀ s ((le_max_right (max L 4) s₀).trans hqs) A ⟨hA, hneg⟩ he hn
      have hd : A.rank + corank A = m * s := by
        simpa [Matrix.rank, corank, Module.finrank_fintype_fun_eq_card] using
          A.mulVecLin.finrank_range_add_finrank_ker
      have hd' : (A.rank : ℝ) + corank A = (m * s : ℕ) := by exact_mod_cast hd
      rw [← hr]
      linarith
    · have he : vals = ∅ := Set.not_nonempty_iff_eq_empty.mp hv
      have h4' : (4 : ℝ) ≤ (m : ℝ) * s := by exact_mod_cast h4
      simp [he]
      linarith

theorem edgeCount_compl_add (G : SimpleGraph V) :
    edgeCount Gᶜ + edgeCount G = (Fintype.card V).choose 2 := by
  classical
  have hUnion : Gᶜ.edgeFinset ∪ G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.compl_adj, SimpleGraph.top_adj]
      exact ⟨fun h => h.elim And.left fun ha => ha.ne, fun h =>
        if ha : G.Adj u v then Or.inr ha else Or.inl ⟨h, ha⟩⟩
  have hDisj : Disjoint Gᶜ.edgeFinset G.edgeFinset := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | h u v => simp [SimpleGraph.compl_adj]
  simp only [edgeCount, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  rw [← Finset.card_union_of_disjoint hDisj, hUnion, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

theorem complement_edges_lt (G : SimpleGraph V) {β : ℝ} (hV : 0 < Fintype.card V)
    (hi : G.indepNum ≤ 2) (hc : (G.cliqueNum : ℝ) < β * Fintype.card V) :
    (edgeCount Gᶜ : ℝ) < β * (Fintype.card V : ℝ)^2 / 2 := by
  classical
  let H := Gᶜ
  have hfree : H.CliqueFree 3 := by
    intro S hS
    have ha : (3 : ℕ) ≤ G.indepNum := by
      simpa [H, hS.card_eq] using hS.isClique.card_le_cliqueNum
    omega
  have hd (v : V) : (H.degree v : ℝ) < β * Fintype.card V := by
    have hind := H.isIndepSet_neighborSet_of_triangleFree hfree v
    have hcl : G.IsClique ((H.neighborFinset v : Finset V) : Set V) := by
      simpa [H, SimpleGraph.isIndepSet_compl] using hind
    exact (by exact_mod_cast hcl.card_le_cliqueNum : (H.degree v : ℝ) ≤ G.cliqueNum).trans_lt hc
  have hs : (∑ v : V, (H.degree v : ℝ)) <
      ∑ _v : V, β * (Fintype.card V : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hV))
    exact fun v _ => hd v
  have he : (∑ v : V, (H.degree v : ℝ)) = 2 * (edgeCount H : ℝ) := by
    have hnat := H.sum_degrees_eq_twice_card_edges
    rw [← SimpleGraph.card_edgeSet] at hnat
    exact_mod_cast (by simpa only [edgeCount, Nat.card_eq_fintype_card] using hnat :
      ∑ v : V, H.degree v = 2 * edgeCount H)
  rw [he] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  change (edgeCount H : ℝ) < _
  linarith [show (Fintype.card V : ℝ) * (β * Fintype.card V) = β * (Fintype.card V : ℝ)^2 by ring]

end ColinDeVerdiere

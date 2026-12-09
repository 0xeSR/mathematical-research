import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Fractional Hadwiger: finite brambles, connected matchings and real weights.
    The only external mathematical input is a parameter of the final theorems.
    The adapter in FractionalHadwiger.lean supplies it from the construction.
    All packing and coloring weights range over the real numbers. -/

open scoped BigOperators
open Finset

noncomputable section
namespace FractionalHadwiger

variable {V : Type}

/-- Exactly the touching-matching definition in the upstream construction. -/
def IsTouchingMatching (G : SimpleGraph V) (M : Finset (Finset V)) : Prop :=
  (∀ e ∈ M, e.card = 2 ∧ G.IsClique (e : Set V)) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    ∃ v ∈ e, ∃ w ∈ f, G.Adj v w)

noncomputable def connectedMatchingNumber (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ M : Finset (Finset V), IsTouchingMatching G M ∧ M.card = n}

/-- Touching includes intersection; no disjointness is imposed on brambles. -/
def Touch (G : SimpleGraph V) (S T : Finset V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ T, x = y ∨ G.Adj x y

/-- The usual bramble, represented by finite vertex sets. The condition for
    S = T is redundant because connected induced graphs are nonempty. -/
def IsBramble (G : SimpleGraph V) (B : Finset (Finset V)) : Prop :=
  (∀ S ∈ B, (G.induce (S : Set V)).Connected) ∧
  (∀ S ∈ B, ∀ T ∈ B, Touch G S T)

variable [instFin : Fintype V] [instDec : DecidableEq V]

/-- Sum of the weights of the sets containing the given vertex. -/
def load (B : Finset (Finset V)) (w : Finset V → ℝ) (v : V) : ℝ :=
  ∑ S ∈ B, if v ∈ S then w S else 0

def Packing (G : SimpleGraph V) (B : Finset (Finset V))
    (w : Finset V → ℝ) : Prop :=
  IsBramble G B ∧ (∀ S ∈ B, 0 ≤ w S) ∧ ∀ v, load B w v ≤ 1

def Coloring (G : SimpleGraph V) (B : Finset (Finset V))
    (w : Finset V → ℝ) : Prop :=
  (∀ S ∈ B, G.IsIndepSet (S : Set V)) ∧
  (∀ S ∈ B, 0 ≤ w S) ∧ ∀ v, 1 ≤ load B w v

def packingValues (G : SimpleGraph V) : Set ℝ :=
  {r | ∃ B : Finset (Finset V), ∃ w : Finset V → ℝ,
      Packing G B w ∧ r = ∑ S ∈ B, w S}

def coloringValues (G : SimpleGraph V) : Set ℝ :=
  {r | ∃ B : Finset (Finset V), ∃ w : Finset V → ℝ,
      Coloring G B w ∧ r = ∑ S ∈ B, w S}

noncomputable def fractionalHadwigerNumber (G : SimpleGraph V) : ℝ :=
  sSup (packingValues G)

noncomputable def fractionalChromaticNumber (G : SimpleGraph V) : ℝ :=
  sInf (coloringValues G)

include instFin instDec

omit instDec in
private theorem matching_card_le (G : SimpleGraph V) (M : Finset (Finset V))
    (hM : IsTouchingMatching G M) : M.card ≤ connectedMatchingNumber G := by
  unfold connectedMatchingNumber
  apply le_csSup
  · refine ⟨Fintype.card (Finset V), ?_⟩
    rintro n ⟨N, _, rfl⟩
    exact Finset.card_le_univ N
  · exact ⟨M, hM, rfl⟩

omit instFin instDec in
private theorem connected_nonempty (G : SimpleGraph V) (S : Finset V)
    (h : (G.induce (S : Set V)).Connected) : S.Nonempty := by
  obtain ⟨x⟩ := h.nonempty
  exact ⟨x.val, x.property⟩

omit instFin instDec in
/-- A connected induced graph on two vertices is an edge. -/
private theorem connected_two_clique (G : SimpleGraph V) (S : Finset V)
    (h : (G.induce (S : Set V)).Connected) (hcard : S.card = 2) :
    G.IsClique (S : Set V) := by
  classical
  intro x hx y hy hxy
  change x ∈ S at hx
  change y ∈ S at hy
  have hpair : ({x, y} : Finset V) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    · simp [hcard, hxy]
  let x' : ↥(S : Set V) := ⟨x, hx⟩
  let y' : ↥(S : Set V) := ⟨y, hy⟩
  have hne : x' ≠ y' := fun he => hxy (congrArg Subtype.val he)
  have hnt : Nontrivial ↥(S : Set V) := ⟨⟨x', y', hne⟩⟩
  obtain ⟨z, hz⟩ := @SimpleGraph.Preconnected.exists_adj_of_nontrivial _ hnt _ h.preconnected x'
  have hz' : G.Adj x z.val := hz
  have hsubset : S ⊆ ({x, y} : Finset V) := by rw [hpair]
  have hzm : z.val ∈ ({x, y} : Finset V) := hsubset z.property
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
  rcases hzm with he | he
  · rw [he] at hz'
    exact (G.irrefl hz').elim
  · simpa [he] using hz'

/-- An eligible edge is a two-vertex bramble member, or a pair of singleton
    members. Pairing singleton members removes the need for a parity lemma. -/
private def Eligible (B : Finset (Finset V)) (e : Finset V) : Prop :=
  e.card = 2 ∧ (e ∈ B ∨ ∀ v ∈ e, ({v} : Finset V) ∈ B)

omit instFin instDec in
private theorem eligible_clique (G : SimpleGraph V) (B : Finset (Finset V))
    (hB : IsBramble G B) {e : Finset V} (he : Eligible B e) :
    G.IsClique (e : Set V) := by
  rcases he.2 with hm | hs
  · exact connected_two_clique G e (hB.1 e hm) he.1
  · intro x hx y hy hxy
    obtain ⟨a, ha, b, hb, hab⟩ := hB.2 {x} (hs x hx) {y} (hs y hy)
    have hax : a = x := Finset.mem_singleton.mp ha
    have hby : b = y := Finset.mem_singleton.mp hb
    subst a
    subst b
    exact hab.resolve_left hxy

omit instFin instDec in
private theorem eligible_witness (B : Finset (Finset V)) {e : Finset V}
    (he : Eligible B e) : ∃ S ∈ B, S ⊆ e := by
  rcases he.2 with hm | hs
  · exact ⟨e, hm, fun _ h => h⟩
  · have hc := he.1
    have hn : e.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hn
    refine ⟨{v}, hs v hv, ?_⟩
    intro x hx
    have hxe : x = v := Finset.mem_singleton.mp hx
    subst x
    exact hv

/-- Finite maximum packing among eligible edges. Every eligible edge meets
    its endpoint union, and at most one singleton bramble member is missed. -/
theorem small_member_cover (G : SimpleGraph V) (B : Finset (Finset V))
    (hB : IsBramble G B) :
    ∃ C : Finset V, C.card ≤ 2 * connectedMatchingNumber G + 1 ∧
      ∀ S ∈ B, S.card ≤ 2 → ∃ v ∈ S, v ∈ C := by
  classical
  let E : Finset (Finset V) := Finset.univ.filter (Eligible B)
  let F : Finset (Finset (Finset V)) := E.powerset.filter
    (fun M => ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f)
  have hF : F.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [F]
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hMsub : M ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1
  have hMd : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f :=
    (Finset.mem_filter.mp hM).2
  have hMe : ∀ e ∈ M, Eligible B e := fun e he =>
    (Finset.mem_filter.mp (hMsub he)).2
  have hmatch : IsTouchingMatching G M := by
    refine ⟨?_, hMd, ?_⟩
    · intro e he
      exact ⟨(hMe e he).1, eligible_clique G B hB (hMe e he)⟩
    · intro e he f hf hne
      obtain ⟨S, hS, hSe⟩ := eligible_witness B (hMe e he)
      obtain ⟨T, hT, hTf⟩ := eligible_witness B (hMe f hf)
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.2 S hS T hT
      refine ⟨x, hSe hx, y, hTf hy, hxy.resolve_left ?_⟩
      intro heq
      have hxf : x ∈ f := by rw [heq]; exact hTf hy
      exact Finset.disjoint_left.mp (hMd e he f hf hne) (hSe hx) hxf
  let U : Finset V := M.biUnion id
  have hU : U.card ≤ 2 * M.card := by
    calc
      U.card ≤ ∑ e ∈ M, e.card := Finset.card_biUnion_le
      _ = ∑ _e ∈ M, (2 : ℕ) := Finset.sum_congr rfl fun e he => (hMe e he).1
      _ = 2 * M.card := by simp [Nat.mul_comm]
  have hhit : ∀ e ∈ E, ∃ v ∈ e, v ∈ U := by
    intro e he
    by_contra hnone
    have hout : ∀ v ∈ e, v ∉ U := by
      intro v hv hu
      exact hnone ⟨v, hv, hu⟩
    have hne : e ∉ M := by
      intro heM
      have hc := (hMe e heM).1
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
      exact hout v hv (Finset.mem_biUnion.mpr ⟨e, heM, hv⟩)
    have hd : ∀ f ∈ M, Disjoint e f := by
      intro f hf
      apply Finset.disjoint_left.mpr
      intro v hv hvf
      exact hout v hv (Finset.mem_biUnion.mpr ⟨f, hf, hvf⟩)
    have hi : insert e M ∈ F := by
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_powerset.mpr
        intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact he
        · exact hMsub hf
      · intro f hf g hg hfg
        rcases Finset.mem_insert.mp hf with rfl | hf
        · rcases Finset.mem_insert.mp hg with rfl | hg
          · exact (hfg rfl).elim
          · exact hd g hg
        · rcases Finset.mem_insert.mp hg with hge | hg
          · rw [hge]
            exact (hd f hf).symm
          · exact hMd f hf g hg hfg
    have hbad := hmax (insert e M) hi
    rw [Finset.card_insert_of_notMem hne] at hbad
    omega
  let R : Finset V := Finset.univ.filter
    (fun v => ({v} : Finset V) ∈ B ∧ v ∉ U)
  have hR : R.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hp : ({x, y} : Finset V) ∈ E := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, Or.inr ?_⟩
      · simp [hxy]
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hx'.1
        · exact hy'.1
    obtain ⟨v, hv, hvU⟩ := hhit _ hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hx'.2 hvU
    · exact hy'.2 hvU
  refine ⟨U ∪ R, ?_, ?_⟩
  · have hcard := Finset.card_union_le U R
    have hm := matching_card_le G M hmatch
    omega
  · intro S hS hc
    have hn := connected_nonempty G S (hB.1 S hS)
    have hp := Finset.card_pos.mpr hn
    rcases (show S.card = 1 ∨ S.card = 2 by omega) with h1 | h2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      refine ⟨v, by simp, ?_⟩
      by_cases hv : v ∈ U
      · exact Finset.mem_union.mpr (Or.inl hv)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hS, hv⟩))
    · have he : S ∈ E := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h2, Or.inl hS⟩
      obtain ⟨v, hv, hu⟩ := hhit S he
      exact ⟨v, hv, Finset.mem_union.mpr (Or.inl hu)⟩

omit instFin in
/-- Incidence double count, over an arbitrary vertex subset. -/
private theorem sum_load (B : Finset (Finset V)) (w : Finset V → ℝ)
    (C : Finset V) :
    (∑ v ∈ C, load B w v) =
      ∑ S ∈ B, ∑ v ∈ C, if v ∈ S then w S else 0 := by
  unfold load
  rw [Finset.sum_comm]

private theorem sum_incidence_univ (S : Finset V) (r : ℝ) :
    (∑ v : V, if v ∈ S then r else 0) = (S.card : ℝ) * r := by
  classical
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter (fun v : V => v ∈ S)) = S := by
    ext v
    simp
  rw [h]
  simp [nsmul_eq_mul]

private theorem total_load (B : Finset (Finset V)) (w : Finset V → ℝ) :
    (∑ v : V, load B w v) = ∑ S ∈ B, (S.card : ℝ) * w S := by
  rw [sum_load]
  exact Finset.sum_congr rfl fun S _ => sum_incidence_univ S (w S)

/-- Main bound for every real weighted bramble; no rounding or LP theorem. -/
theorem weighted_bramble_bound (G : SimpleGraph V) (B : Finset (Finset V))
    (w : Finset V → ℝ) (h : Packing G B w) :
    3 * (∑ S ∈ B, w S) ≤
      (Fintype.card V : ℝ) + 4 * (connectedMatchingNumber G : ℝ) + 2 := by
  classical
  obtain ⟨C, hC, hhit⟩ := small_member_cover G B h.1
  have hlocal : ∀ S ∈ B, 3 * w S ≤ (S.card : ℝ) * w S +
      2 * (∑ v ∈ C, if v ∈ S then w S else 0) := by
    intro S hS
    have hw := h.2.1 S hS
    have hsum : 0 ≤ ∑ v ∈ C, if v ∈ S then w S else 0 :=
      Finset.sum_nonneg fun v _ => by split <;> linarith
    by_cases hsmall : S.card ≤ 2
    · obtain ⟨v, hvS, hvC⟩ := hhit S hS hsmall
      have hterm : w S ≤ ∑ u ∈ C, if u ∈ S then w S else 0 := by
        have hh := Finset.single_le_sum
          (f := fun u : V => if u ∈ S then w S else 0)
          (fun u (_ : u ∈ C) => by split <;> linarith) hvC
        simpa [hvS] using hh
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr
        (connected_nonempty G S (h.1.1 S hS))
      have hposR : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hpos
      have hh := mul_le_mul_of_nonneg_right hposR hw
      linarith
    · have hbig : 3 ≤ S.card := by omega
      have hbigR : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hbig
      have hh := mul_le_mul_of_nonneg_right hbigR hw
      linarith
  have hall := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hall
  rw [← total_load, ← sum_load] at hall
  have htot : (∑ v : V, load B w v) ≤ (Fintype.card V : ℝ) := by
    calc
      _ ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ => h.2.2 v
      _ = _ := by simp
  have hcov : (∑ v ∈ C, load B w v) ≤ (C.card : ℝ) := by
    calc
      _ ≤ ∑ _v ∈ C, (1 : ℝ) := Finset.sum_le_sum fun v _ => h.2.2 v
      _ = _ := by simp
  have hCR : (C.card : ℝ) ≤ 2 * (connectedMatchingNumber G : ℝ) + 1 := by
    exact_mod_cast hC
  linarith

omit instFin in
theorem packingValues_nonempty (G : SimpleGraph V) :
    (packingValues G).Nonempty := by
  refine ⟨0, ∅, fun _ => 0, ?_, by simp⟩
  simp [Packing, IsBramble, load]

/-- The fractional Hadwiger number, with unrestricted real weights. -/
theorem fractional_hadwiger_matching_bound (G : SimpleGraph V) :
    3 * fractionalHadwigerNumber G ≤
      (Fintype.card V : ℝ) + 4 * (connectedMatchingNumber G : ℝ) + 2 := by
  have hsup : fractionalHadwigerNumber G ≤
      ((Fintype.card V : ℝ) + 4 * (connectedMatchingNumber G : ℝ) + 2) / 3 := by
    unfold fractionalHadwigerNumber
    apply csSup_le (packingValues_nonempty G)
    rintro r ⟨B, w, h, rfl⟩
    linarith [weighted_bramble_bound G B w h]
  linarith

/-- Summing coverage constraints and using the independence bound. -/
theorem weighted_coloring_lower (G : SimpleGraph V) (B : Finset (Finset V))
    (w : Finset V → ℝ) (h : Coloring G B w) (hα : G.indepNum ≤ 2) :
    (Fintype.card V : ℝ) / 2 ≤ ∑ S ∈ B, w S := by
  have hsum : (Fintype.card V : ℝ) ≤ ∑ v : V, load B w v := by
    calc
      _ = ∑ _v : V, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun v _ => h.2.2 v
  have hloc : ∀ S ∈ B, (S.card : ℝ) * w S ≤ 2 * w S := by
    intro S hS
    have hcard : S.card ≤ 2 := (h.1 S hS).card_le_indepNum.trans hα
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (h.2.1 S hS)
  have htotal := Finset.sum_le_sum hloc
  rw [← total_load, ← Finset.mul_sum] at htotal
  linarith

/-- A proper k-coloring gives a fractional coloring of total weight at most k.
    The image of the color fibers automatically merges duplicate empty sets. -/
private theorem coloring_from_proper (G : SimpleGraph V) {k : ℕ}
    (c : G.Coloring (Fin k)) : ∃ r ∈ coloringValues G, r ≤ (k : ℝ) := by
  classical
  let fiber : Fin k → Finset V := fun i => Finset.univ.filter fun v => c v = i
  let B : Finset (Finset V) := Finset.univ.image fiber
  let w : Finset V → ℝ := fun _ => 1
  have hB : Coloring G B w := by
    refine ⟨?_, ?_, ?_⟩
    · intro S hS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      intro x hx y hy _ hxy
      have hx' : c x = i := (Finset.mem_filter.mp (show x ∈ fiber i from hx)).2
      have hy' : c y = i := (Finset.mem_filter.mp (show y ∈ fiber i from hy)).2
      exact c.valid hxy (hx'.trans hy'.symm)
    · intro S hS
      norm_num [w]
    · intro v
      have hvB : fiber (c v) ∈ B := Finset.mem_image.mpr
        ⟨c v, Finset.mem_univ _, rfl⟩
      have hv : v ∈ fiber (c v) := by simp [fiber]
      unfold load
      have hh := Finset.single_le_sum
        (f := fun S : Finset V => if v ∈ S then w S else 0)
        (fun S (_ : S ∈ B) => by by_cases hvS : v ∈ S <;> simp [w, hvS]) hvB
      simpa [hv, w] using hh
  refine ⟨∑ S ∈ B, w S, ⟨B, w, hB, rfl⟩, ?_⟩
  have hcard : B.card ≤ k := by
    simpa [B] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
      (f := fiber))
  simpa [w] using (show (B.card : ℝ) ≤ (k : ℝ) by exact_mod_cast hcard)

theorem coloringValues_nonempty (G : SimpleGraph V) :
    (coloringValues G).Nonempty := by
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  obtain ⟨r, hr, _⟩ := coloring_from_proper G c
  exact ⟨r, hr⟩

omit instFin in
private theorem coloringValues_bddBelow (G : SimpleGraph V) :
    BddBelow (coloringValues G) := by
  refine ⟨0, ?_⟩
  rintro r ⟨B, w, h, rfl⟩
  exact Finset.sum_nonneg h.2.1

theorem fractional_chromatic_lower (G : SimpleGraph V) (hα : G.indepNum ≤ 2) :
    (Fintype.card V : ℝ) / 2 ≤ fractionalChromaticNumber G := by
  unfold fractionalChromaticNumber
  apply le_csInf (coloringValues_nonempty G)
  rintro r ⟨B, w, h, rfl⟩
  exact weighted_coloring_lower G B w h hα

theorem fractional_chromatic_le_chromatic (G : SimpleGraph V) :
    fractionalChromaticNumber G ≤ (G.chromaticNumber.toNat : ℝ) := by
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  obtain ⟨r, hr, hle⟩ := coloring_from_proper G c
  exact (csInf_le (coloringValues_bddBelow G) hr).trans hle

omit instFin instDec

/-- The exact external construction statement, not an added axiom. -/
def ConstructionStatement : Prop :=
  ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ ∃ G : SimpleGraph (Fin n),
    G.indepNum ≤ 2 ∧ 100 * connectedMatchingNumber G < n

/-- One graph gives the full strict chain. -/
theorem separation_of_small_matching {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 5 ≤ n) (hα : G.indepNum ≤ 2)
    (hc : 100 * connectedMatchingNumber G < n) :
    fractionalHadwigerNumber G < 26 * (n : ℝ) / 75 + 2 / 3 ∧
    26 * (n : ℝ) / 75 + 2 / 3 < (n : ℝ) / 2 ∧
    (n : ℝ) / 2 ≤ fractionalChromaticNumber G ∧
    fractionalChromaticNumber G ≤ (G.chromaticNumber.toNat : ℝ) := by
  have hcR : 100 * (connectedMatchingNumber G : ℝ) < (n : ℝ) := by exact_mod_cast hc
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbound := fractional_hadwiger_matching_bound G
  simp only [Fintype.card_fin] at hbound
  refine ⟨by linarith, by linarith, ?_, fractional_chromatic_le_chromatic G⟩
  simpa only [Fintype.card_fin] using fractional_chromatic_lower G hα

theorem arbitrarily_large_counterexamples (hbuild : ConstructionStatement) (L : ℕ) :
    ∃ n : ℕ, L ≤ n ∧ 5 ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      fractionalHadwigerNumber G < 26 * (n : ℝ) / 75 + 2 / 3 ∧
      26 * (n : ℝ) / 75 + 2 / 3 < (n : ℝ) / 2 ∧
      (n : ℝ) / 2 ≤ fractionalChromaticNumber G ∧
      fractionalChromaticNumber G ≤ (G.chromaticNumber.toNat : ℝ) := by
  obtain ⟨n, hn, G, hα, hc⟩ := hbuild (max L 5)
  have hn5 : 5 ≤ n := (le_max_right L 5).trans hn
  exact ⟨n, (le_max_left L 5).trans hn, hn5, G,
    separation_of_small_matching G hn5 hα hc⟩

/-- OPG part (c): even the fractional/fractional inequality fails. -/
theorem disprove_fractional_fractional (hbuild : ConstructionStatement) :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      fractionalChromaticNumber G ≤ fractionalHadwigerNumber G := by
  intro hall
  obtain ⟨n, _, _, G, h1, h2, h3, _⟩ := arbitrarily_large_counterexamples hbuild 5
  have h := hall n G
  linarith

/-- OPG part (b): integral coloring versus fractional clique minors. -/
theorem disprove_integral_fractional (hbuild : ConstructionStatement) :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (G.chromaticNumber.toNat : ℝ) ≤ fractionalHadwigerNumber G := by
  intro hall
  obtain ⟨n, _, _, G, h1, h2, h3, h4⟩ := arbitrarily_large_counterexamples hbuild 5
  have h := hall n G
  linarith

/-- Additive separation grows linearly. -/
theorem additive_gap (hbuild : ConstructionStatement) (L : ℕ) :
    ∃ n : ℕ, L ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      (23 : ℝ) * n / 150 - 2 / 3 <
        fractionalChromaticNumber G - fractionalHadwigerNumber G := by
  obtain ⟨n, hn, _, G, h1, _, h3, _⟩ := arbitrarily_large_counterexamples hbuild L
  exact ⟨n, hn, G, by linarith⟩

/-- Every multiplicative factor below 75/52 is achieved, at arbitrarily
    large orders. The coefficient is restricted to nonnegative reals. -/
theorem multiplicative_gap (hbuild : ConstructionStatement) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c < 75 / 52) (L : ℕ) :
    ∃ n : ℕ, L ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      c * fractionalHadwigerNumber G < fractionalChromaticNumber G := by
  let d : ℝ := 1 / 2 - 26 * c / 75
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * c / 3) / d)
  obtain ⟨n, hn, _, G, h1, _, h3, _⟩ :=
    arbitrarily_large_counterexamples hbuild (max L K)
  have hKn : K ≤ n := (le_max_right L K).trans hn
  have hKnR : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hKn
  have hlarge : 2 * c / 3 < (n : ℝ) * d :=
    (div_lt_iff₀ hd).mp (hK.trans_le hKnR)
  have hmul := mul_le_mul_of_nonneg_left h1.le hc0
  refine ⟨n, (le_max_left L K).trans hn, G, ?_⟩
  dsimp [d] at hlarge
  nlinarith [hlarge, hmul, h3]

end FractionalHadwiger

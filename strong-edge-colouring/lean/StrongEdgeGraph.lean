import StrongEdgeColouring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open SimpleGraph Set
noncomputable section
namespace StrongEdgeColouring

abbrev PendantVertices (V : Type) (b : ℕ) := V ⊕ (V × Fin b)

def attach {V : Type} (G : SimpleGraph V) (b : ℕ) : SimpleGraph (PendantVertices V b) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr v => u = v.1
    | .inr u, .inl v => u.1 = v
    | .inr _, .inr _ => False
  symm := ⟨by intro x y h; cases x <;> cases y <;> first | exact G.symm h | exact h.symm | exact h⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl v => exact G.loopless.irrefl v h
    | inr _ => exact h⟩

private def parent {V : Type} {b : ℕ} : PendantVertices V b → V
  | .inl u => u
  | .inr u => u.1

private def traceCore {V : Type} {b : ℕ} (B : Set (PendantVertices V b)) : Set V :=
  Sum.inl ⁻¹' B

private theorem leaf_adj_iff {V : Type} {G : SimpleGraph V} {b : ℕ}
    (p : V × Fin b) (z : PendantVertices V b) :
    (attach G b).Adj (.inr p) z ↔ z = .inl p.1 := by
  cases z <;> simp [attach,eq_comm]

private theorem leaf_parent_mem {V : Type} {G : SimpleGraph V} {b : ℕ}
    {B : Set (PendantVertices V b)} (hB : ((attach G b).induce B).Connected)
    {p : V × Fin b} (hp : .inr p ∈ B) {z : PendantVertices V b} (hz : z ∈ B)
    (hne : z ≠ .inr p) : .inl p.1 ∈ B := by
  let : Nontrivial B := ⟨⟨⟨z,hz⟩, ⟨.inr p,hp⟩, fun he => hne (congrArg Subtype.val he)⟩⟩
  obtain ⟨w,hw⟩ := hB.preconnected.exists_adj_of_nontrivial ⟨.inr p,hp⟩
  have had : (attach G b).Adj (.inr p) w.val := hw
  exact (leaf_adj_iff p w.val).mp had ▸ w.property

private theorem trace_connected {V : Type} {G : SimpleGraph V} {b : ℕ}
    {B : Set (PendantVertices V b)} (hB : ((attach G b).induce B).Connected)
    (hc : (traceCore B).Nonempty) : (G.induce (traceCore B)).Connected := by
  obtain ⟨v,hv⟩ := hc
  let core (z : B) : traceCore B := ⟨parent z.val, by
    obtain ⟨z,hz⟩ := z
    cases z with
    | inl z => exact hz
    | inr p => exact leaf_parent_mem hB hz (show .inl v ∈ B from hv) (by simp)⟩
  rw [SimpleGraph.connected_iff]
  constructor
  · intro x y
    have hwalk := hB.preconnected (⟨.inl x.val,x.property⟩ : B) ⟨.inl y.val,y.property⟩
    have mapReach {p q : B} (h : ((attach G b).induce B).Reachable p q) :
        (G.induce (traceCore B)).Reachable (core p) (core q) := by
      rw [SimpleGraph.reachable_eq_reflTransGen] at h
      induction h with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail z w hstep hzw ih =>
          apply ih.trans
          have had : (attach G b).Adj z.val w.val := hzw
          obtain ⟨z,hz⟩ := z
          obtain ⟨w,hw⟩ := w
          cases z <;> cases w
          · exact SimpleGraph.Adj.reachable had
          · have he : _ = _ := had
            have heq : core ⟨_,hz⟩ = core ⟨_,hw⟩ := Subtype.ext he
            rw [heq]
          · have he : _ = _ := had
            have heq : core ⟨_,hz⟩ = core ⟨_,hw⟩ := Subtype.ext he
            rw [heq]
          · exact False.elim had
    exact mapReach hwalk
  · exact ⟨⟨v,hv⟩⟩

def CliqueMinor {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ B : Fin k → Set V, (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → ∃ v ∈ B i, ∃ w ∈ B j, G.Adj v w)

/-- Adding private leaves preserves exclusion of complete minors of order at least three. -/
theorem cliqueMinor_core {V : Type} {G : SimpleGraph V} {b k : ℕ} (hk : 3 ≤ k) :
    CliqueMinor (attach G b) k → CliqueMinor G k := by
  intro h
  obtain ⟨B,hcon,hdis,hedge⟩ := h
  have hcore (i : Fin k) : (traceCore (B i)).Nonempty := by
    by_contra hno
    obtain ⟨v,hv⟩ := (hcon i).nonempty
    cases v with
    | inl a => exact hno ⟨a,hv⟩
    | inr p =>
      have only (z : PendantVertices V b) (hz : z ∈ B i) : z = .inr p := by
        by_contra hn
        exact hno ⟨_,leaf_parent_mem (hcon i) hv hz hn⟩
      have jex : ∃ j : Fin k, j ≠ i := by
        by_contra! h
        have huniv : (Finset.univ : Finset (Fin k)) ⊆ {i} := by
          intro x _
          simpa using h x
        have := Finset.card_le_card huniv
        simp at this
        omega
      obtain ⟨j,hji⟩ := jex
      have lex : ∃ l : Fin k, l ≠ i ∧ l ≠ j := by
        by_contra! h
        have huniv : (Finset.univ : Finset (Fin k)) ⊆ {i,j} := by
          intro x _
          by_cases hxi : x = i
          · simp [hxi]
          · simp [h x hxi]
        have hh := (Finset.card_le_card huniv).trans Finset.card_le_two
        simp at hh
        omega
      obtain ⟨l,hli,hlj⟩ := lex
      have hparent {j : Fin k} (hji : i ≠ j) : .inl p.1 ∈ B j := by
        obtain ⟨x,hx,y,hy,hxy⟩ := hedge i j hji
        rw [only x hx] at hxy
        exact (leaf_adj_iff p y).mp hxy ▸ hy
      exact Set.disjoint_left.mp (hdis j l hlj.symm) (hparent hji.symm) (hparent hli.symm)
  refine ⟨fun i => traceCore (B i), fun i => trace_connected (hcon i) (hcore i), ?_, ?_⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hdis i j hij) hi hj
  · intro i j hij
    obtain ⟨x,hx,y,hy,hxy⟩ := hedge i j hij
    obtain ⟨xi,hxi⟩ := hcore i
    obtain ⟨yj,hyj⟩ := hcore j
    cases x with
    | inr p =>
      have hp := leaf_parent_mem (hcon i) hx (show .inl xi ∈ B i from hxi) (by simp)
      rw [(leaf_adj_iff p y).mp hxy] at hy
      exact False.elim (Set.disjoint_left.mp (hdis i j hij) hp hy)
    | inl x =>
      cases y with
      | inl y => exact ⟨x,hx,y,hy,hxy⟩
      | inr q =>
        have hp := leaf_parent_mem (hcon j) hy (show .inl yj ∈ B j from hyj) (by simp)
        have he : x = q.1 := hxy
        rw [he] at hx
        exact False.elim (Set.disjoint_left.mp (hdis i j hij) hx hp)

/-- Existence of a strong edge colouring using at most q colours. The
function is specified on oriented pairs and agrees on opposite orientations. -/
def StrongColorable {V : Type} (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ c : V → V → Fin q,
    (∀ u v, G.Adj u v → c u v = c v u) ∧
    ∀ u v x y, G.Adj u v → G.Adj x y →
      ¬ ((u=x ∧ v=y) ∨ (u=y ∧ v=x)) →
      (u=x ∨ u=y ∨ v=x ∨ v=y ∨ G.Adj u x ∨ G.Adj u y ∨ G.Adj v x ∨ G.Adj v y) →
      c u v ≠ c x y

theorem strong_colour_pendant_lower {V : Type} [Fintype V] (G : SimpleGraph V)
    (hα : G.indepNum ≤ 2) (b q : ℕ) (h : StrongColorable (attach G b) q) :
    Fintype.card V * b ≤ 2*q := by
  classical
  obtain ⟨c,_,hc⟩ := h
  simpa using pendant_colour_count G.Adj
    (fun p : V × Fin b => c (.inl p.1) (.inr p))
    (fun A hA => (SimpleGraph.IsIndepSet.card_le_indepNum (by
      intro x hx y hy hxy
      exact hA x hx y hy hxy)).trans hα)
    (fun p q he hpq => by
      have hd : ¬ (((Sum.inl p.1 : PendantVertices V b) = Sum.inl q.1 ∧
          (Sum.inr p : PendantVertices V b) = Sum.inr q) ∨
          ((Sum.inl p.1 : PendantVertices V b) = Sum.inr q ∧
            (Sum.inr p : PendantVertices V b) = Sum.inl q.1)) := by simp [hpq]
      have hne := hc (.inl p.1) (.inr p) (.inl q.1) (.inr q) rfl rfl hd
      constructor
      · intro h
        exact hne (Or.inl (congrArg Sum.inl h)) he
      · intro h
        exact hne (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) he)

theorem attach_maxDegree {V : Type} [Fintype V] (G : SimpleGraph V) (b : ℕ)
    (hn : 1 ≤ Fintype.card V) [DecidableRel (attach G b).Adj] :
    (attach G b).maxDegree ≤ Fintype.card V + b := by
  classical
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro u
  cases u with
  | inl u =>
    let f : (attach G b).neighborSet (.inl u) → V ⊕ Fin b := fun z =>
      match z.val with
      | .inl v => .inl v
      | .inr p => .inr p.2
    have hin : Function.Injective f := by
      rintro ⟨x,hx⟩ ⟨y,hy⟩ he
      apply Subtype.ext
      cases x with
      | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl (Sum.inl.inj he)
        | inr _ => simp [f] at he
      | inr x =>
        cases y with
        | inl _ => simp [f] at he
        | inr y =>
          have hx' : u = x.1 := hx
          have hy' : u = y.1 := hy
          exact congrArg Sum.inr (Prod.ext (hx'.symm.trans hy') (Sum.inr.inj he))
    have hc := Fintype.card_le_of_injective f hin
    simpa [SimpleGraph.degree, SimpleGraph.neighborFinset, Nat.add_comm] using hc
  | inr p =>
    let f : (attach G b).neighborSet (.inr p) → Fin 1 := fun _ => 0
    have hin : Function.Injective f := by
      intro x y _
      apply Subtype.ext
      exact ((leaf_adj_iff p x.val).mp x.property).trans ((leaf_adj_iff p y.val).mp y.property).symm
    have hc := Fintype.card_le_of_injective f hin
    have h1 : (attach G b).degree (.inr p) ≤ 1 := by
      simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using hc
    omega

def maximumDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact G.maxDegree

def excludedOrder (n : ℕ) : ℕ := (⌈(26 : ℝ)*n/75+2/3⌉ : ℤ).toNat

theorem excludedOrder_at_least_three {n : ℕ} (hn : 8 ≤ n) : 3 ≤ excludedOrder n := by
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have h := Int.le_ceil ((26:ℝ)*n/75+2/3)
  have hh : (3:ℝ) ≤ (⌈(26:ℝ)*n/75+2/3⌉ : ℝ) := by linarith
  have hi : (3:ℤ) ≤ ⌈(26:ℝ)*n/75+2/3⌉ := by exact_mod_cast hh
  exact Int.toNat_le_toNat hi

/-- The leaf attachment gives a strict counterexample from any of the cores
in the paper, using the exact excluded order and the maximum degree. -/
theorem strong_bound_fails_on_attachment {n : ℕ} (hn : 8 ≤ n)
    (G : SimpleGraph (Fin n)) (hα : G.indepNum ≤ 2) (hG : ¬ CliqueMinor G (excludedOrder n)) :
    ¬ CliqueMinor (attach G (100*n)) (excludedOrder n) ∧
    ¬ ∃ q : ℕ, (q:ℝ) ≤ ((excludedOrder n:ℝ)-1/2) * maximumDegree (attach G (100*n)) ∧
      StrongColorable (attach G (100*n)) q := by
  classical
  constructor
  · exact fun h => hG (cliqueMinor_core (excludedOrder_at_least_three hn) h)
  · rintro ⟨q,hq,hcol⟩
    have hc := strong_colour_pendant_lower G hα (100*n) q hcol
    simp only [Fintype.card_fin] at hc
    have hqlo : 50*(n:ℝ)^2 ≤ q := by
      have hcr : (n:ℝ)*(100*n) ≤ 2*(q:ℝ) := by exact_mod_cast hc
      nlinarith
    have hD : maximumDegree (attach G (100*n)) ≤ 101*n := by
      have h := attach_maxDegree G (100*n) (by simpa using (show 1 ≤ n by omega))
      simp only [Fintype.card_fin] at h
      unfold maximumDegree
      omega
    have h := quantitative_violation hn hD
    have hnonneg : 0 ≤ (⌈(26:ℝ)*n/75+2/3⌉ : ℤ) := by
      exact_mod_cast (le_trans (by positivity : 0 ≤ (26:ℝ)*n/75+2/3) (Int.le_ceil _))
    have hk : (excludedOrder n:ℝ) = (⌈(26:ℝ)*n/75+2/3⌉ : ℝ) := by
      unfold excludedOrder
      exact_mod_cast (Int.toNat_of_nonneg hnonneg)
    rw [hk] at hq
    exact (not_lt_of_ge (hqlo.trans hq)) h

end StrongEdgeColouring

#print axioms StrongEdgeColouring.cliqueMinor_core
#print axioms StrongEdgeColouring.strong_colour_pendant_lower
#print axioms StrongEdgeColouring.attach_maxDegree
#print axioms StrongEdgeColouring.strong_bound_fails_on_attachment

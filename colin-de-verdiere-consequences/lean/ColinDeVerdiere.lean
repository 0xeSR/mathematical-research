import ColinDeVerdiereStress
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-! Three consequences of source Theorems 1.2 and 3.1. The two source
statements are theorem hypotheses. -/

open scoped BigOperators

noncomputable section
namespace ColinDeVerdiere

variable {V : Type} [Fintype V]

def edgeThreshold (n t : ℕ) : ℝ := (t : ℝ) * n - ((t + 1).choose 2 : ℝ)

def dimensionMargin (n : ℕ) : ℝ := 7 * (n : ℝ)^2 / 64 - (n : ℝ) / 4

theorem complement_mu_sq_lt (G : SimpleGraph V) {β : ℝ} (hp : 0 < Fintype.card V)
    (hi : G.indepNum ≤ 2) (hc : (G.cliqueNum : ℝ) < β * Fintype.card V) :
    (mu Gᶜ : ℝ)^2 < 2 * Fintype.card V + β * (Fintype.card V : ℝ)^2 := by
  have h := mu_dimension Gᶜ
  have hd : ((mu Gᶜ + 1).choose 2 : ℝ) ≤ (Fintype.card V : ℝ) + edgeCount Gᶜ := by
    exact_mod_cast h
  simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one] at hd
  have hnon : 0 ≤ (mu Gᶜ : ℝ) := Nat.cast_nonneg _
  linarith [complement_edges_lt G hp hi hc,
    show ((mu Gᶜ : ℝ) + 1) * ((mu Gᶜ : ℝ) + 1 - 1) =
      (mu Gᶜ : ℝ)^2 + mu Gᶜ by ring]

private theorem square_lt_bound {x y : ℝ} (hy : 0 ≤ y) (hsq : x^2 < y^2) : x < y := by
  by_contra! h
  have hx := hy.trans h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx hy)]

/-- The common finite-graph calculation used by all three disproofs. -/
theorem fixed_graph_bounds (G : SimpleGraph V) {β : ℝ} {n t : ℕ}
    (hn : Fintype.card V = n) (h64 : 64 ≤ n) (ht : n = 2 * t)
    (hβ : β ≤ 1 / 32) (hi : G.indepNum ≤ 2) (hc : (G.cliqueNum : ℝ) < β * n)
    (hmu : (mu G : ℝ) + 1 < (n : ℝ) / 2) :
    (mu G : ℝ) + mu Gᶜ < 3 * (n : ℝ) / 4 - 1 ∧
    3 * (n : ℝ) / 4 - 1 < (n : ℝ) - 2 ∧
    mu G ≤ t ∧ 0 < dimensionMargin n ∧
    dimensionMargin n < (edgeCount G : ℝ) - edgeThreshold n t ∧
    edgeThreshold n (mu G + 1) < edgeCount G ∧
    ∀ p : V → Fin t → ℝ, dimensionMargin n < stressDim G p := by
  have hp : 0 < Fintype.card V := by omega
  have hc' : (G.cliqueNum : ℝ) < β * Fintype.card V := hn.symm ▸ hc
  have hsq := complement_mu_sq_lt G hp hi hc'
  have hF := complement_edges_lt G hp hi hc'
  have he := edgeCount_compl_add G
  rw [hn] at hsq hF he
  have hR : (64 : ℝ) ≤ n := by exact_mod_cast h64
  have hnR : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have htR : (n : ℝ) = 2 * t := by exact_mod_cast ht
  have hβn : β * (n : ℝ)^2 ≤ (1 / 32 : ℝ) * (n : ℝ)^2 :=
    mul_le_mul_of_nonneg_right hβ (sq_nonneg _)
  have hmuc : (mu Gᶜ : ℝ) < (n : ℝ) / 4 := by
    apply square_lt_bound (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) hnR]
  have hmut : mu G ≤ t := by
    exact_mod_cast (show (mu G : ℝ) ≤ t by linarith)
  have hpositive : 0 < dimensionMargin n := by
    unfold dimensionMargin
    have hnpos : 0 < (n : ℝ) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) hnR]
  have he' : (edgeCount Gᶜ : ℝ) + edgeCount G = (n.choose 2 : ℝ) := by exact_mod_cast he
  have hthreshold : edgeThreshold n t = 3 * (n : ℝ)^2 / 8 - (n : ℝ) / 4 := by
    simp only [edgeThreshold, Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
    rw [htR]
    ring
  have hdense : dimensionMargin n < (edgeCount G : ℝ) - edgeThreshold n t := by
    rw [hthreshold]
    unfold dimensionMargin
    rw [Nat.cast_choose_two] at he'
    nlinarith
  have hweak : edgeThreshold n (mu G + 1) < edgeThreshold n t := by
    have hlt : (mu G : ℝ) + 1 < t := by linarith
    have htpos : 0 < (t : ℝ) := by linarith
    have hprod := mul_pos (sub_pos.mpr hlt)
      (show 0 < (n : ℝ) - ((t : ℝ) + ((mu G : ℝ) + 1) + 1) / 2 by linarith)
    simp only [edgeThreshold, Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
    nlinarith only [hprod]
  refine ⟨by linarith, by linarith, hmut, hpositive, hdense, hweak.trans (by linarith), ?_⟩
  intro p
  have hs := stress_dimension_real G p (by omega : t + 1 ≤ Fintype.card V)
  rw [hn] at hs
  exact hdense.trans_le hs

/-- Arbitrarily large even orders with the paper's explicit edge and stress margins. -/
theorem fixed_margin_family (hb : SourceBaseGraphs) (hm : SourceMatrixObstruction) (L : ℕ) :
    ∃ m s t : ℕ, L ≤ m * s ∧ 64 ≤ m * s ∧ m * s = 2 * t ∧
      ∃ G : SimpleGraph (Fin m × Fin s),
        (mu G : ℝ) + mu Gᶜ < 3 * ((m * s : ℕ) : ℝ) / 4 - 1 ∧
        3 * ((m * s : ℕ) : ℝ) / 4 - 1 < ((m * s : ℕ) : ℝ) - 2 ∧
        mu G ≤ t ∧ 0 < dimensionMargin (m * s) ∧
        dimensionMargin (m * s) < (edgeCount G : ℝ) - edgeThreshold (m * s) t ∧
        edgeThreshold (m * s) (mu G + 1) < edgeCount G ∧
        ∀ p : (Fin m × Fin s) → Fin t → ℝ, dimensionMargin (m * s) < stressDim G p := by
  obtain ⟨β₀, hβ₀, hfamily⟩ := extracted_family hb hm
  let β : ℝ := min β₀ (1 / 32)
  obtain ⟨m, s, hL, _, ⟨t, ht⟩, G, hi, hc, hmu⟩ :=
    hfamily β (lt_min hβ₀ (by norm_num)) (min_le_left _ _) (max L 64)
  have h64 := (le_max_right L 64).trans hL
  have heven : m * s = 2 * t := by omega
  exact ⟨m, s, t, (le_max_left L 64).trans hL, h64, heven, G,
    fixed_graph_bounds G (by simp) h64 heven (min_le_right _ _) hi hc hmu⟩

/-- Simultaneous density, complement, and parameter-sum bounds at each tolerance. -/
theorem asymptotic_family (hb : SourceBaseGraphs) (hm : SourceMatrixObstruction)
    (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ m s : ℕ, L ≤ m * s ∧ Even (m * s) ∧ ∃ G : SimpleGraph (Fin m × Fin s),
      1 - ε < (edgeCount G : ℝ) / ((m * s).choose 2 : ℝ) ∧
      (edgeCount G : ℝ) / ((m * s).choose 2 : ℝ) ≤ 1 ∧
      (mu Gᶜ : ℝ) / ((m * s : ℕ) : ℝ) < ε ∧
      (mu G : ℝ) + mu Gᶜ < (1 / 2 + ε) * ((m * s : ℕ) : ℝ) := by
  obtain ⟨β₀, hβ₀, hfamily⟩ := extracted_family hb hm
  let β := min β₀ (min (ε^2 / 2) (ε / 2))
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε^2)
  obtain ⟨m, s, hNms, h4, heven, G, hi, hc, hmu⟩ :=
    hfamily β (lt_min hβ₀ (lt_min (by positivity) (by positivity)))
      (min_le_left _ _) (max L N)
  let n := m * s
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right L N).trans hNms
  have hεsq : 0 < ε^2 := by positivity
  have hscale : 4 < (n : ℝ) * ε^2 := (div_lt_iff₀ hεsq).mp (hN.trans_le hNn)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast h4
  have hnpos : 0 < (n : ℝ) := by linarith
  have hβn : β * (n : ℝ)^2 ≤ ε^2 / 2 * (n : ℝ)^2 :=
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _)
  have hGpos : 0 < Fintype.card (Fin m × Fin s) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using (show 0 < m * s by omega)
  have hs := complement_mu_sq_lt G hGpos hi (by simpa using hc)
  simp only [Fintype.card_prod, Fintype.card_fin] at hs
  have hmuc : (mu Gᶜ : ℝ) < ε * n := by
    apply square_lt_bound (mul_nonneg hε.le hn)
    nlinarith [mul_nonneg (sub_nonneg.mpr hscale.le) hn]
  have hF := complement_edges_lt G hGpos hi (by simpa using hc)
  simp only [Fintype.card_prod, Fintype.card_fin] at hF
  have hβε : β ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hshape : (n : ℝ)^2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith [mul_nonneg hn (show 0 ≤ (n : ℝ) - 2 by linarith)]
  have hsmall : (edgeCount Gᶜ : ℝ) < ε * (n.choose 2 : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right hβε (sq_nonneg (n : ℝ))
    have h₂ := mul_le_mul_of_nonneg_left hshape hε.le
    linarith only [h₁, h₂, show (edgeCount Gᶜ : ℝ) < β * (n : ℝ)^2 / 2 from hF]
  have hposChoose : 0 < (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    exact div_pos (mul_pos hnpos (by linarith)) (by norm_num)
  have heN : edgeCount Gᶜ + edgeCount G = n.choose 2 := by
    simpa [n] using edgeCount_compl_add G
  have he : (edgeCount Gᶜ : ℝ) + edgeCount G = (n.choose 2 : ℝ) := by exact_mod_cast heN
  refine ⟨m, s, (le_max_left L N).trans hNms, heven, G, ?_, ?_, ?_, ?_⟩
  · exact (lt_div_iff₀ hposChoose).mpr (by linarith only [he, hsmall])
  · exact (div_le_iff₀ hposChoose).mpr
      (by linarith only [he, (Nat.cast_nonneg (edgeCount Gᶜ) : (0 : ℝ) ≤ edgeCount Gᶜ)])
  · exact (div_lt_iff₀ hnpos).mpr hmuc
  · change (mu G : ℝ) + mu Gᶜ < (1 / 2 + ε) * (n : ℝ)
    linarith

/-- The asymptotic complement inequality in Theorem 1 of the note. -/
theorem asymptotic_complement (hb : SourceBaseGraphs) (hm : SourceMatrixObstruction)
    (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ m s : ℕ, L ≤ m * s ∧ Even (m * s) ∧ ∃ G : SimpleGraph (Fin m × Fin s),
      (mu G : ℝ) + mu Gᶜ < (1 / 2 + ε) * ((m * s : ℕ) : ℝ) := by
  obtain ⟨m, s, hL, he, G, _, _, _, hsum⟩ := asymptotic_family hb hm ε hε L
  exact ⟨m, s, hL, he, G, hsum⟩

open Filter in
open scoped Topology in
/-- The sequence and all three limits or limiting bounds in Section 7. -/
theorem asymptotic_sequence (hb : SourceBaseGraphs) (hm : SourceMatrixObstruction) :
    ∃ (m s : ℕ → ℕ) (G : ∀ j, SimpleGraph (Fin (m j) × Fin (s j))),
      (∀ j, Even (m j * s j)) ∧
      Tendsto (fun j => m j * s j) atTop atTop ∧
      Tendsto (fun j => (edgeCount (G j) : ℝ) / ((m j * s j).choose 2 : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun j => (mu (G j)ᶜ : ℝ) / ((m j * s j : ℕ) : ℝ)) atTop (𝓝 0) ∧
      limsup (fun j => ((mu (G j) : ℝ) + mu (G j)ᶜ) / ((m j * s j : ℕ) : ℝ)) atTop ≤ 1 / 2 := by
  let η (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hη : ∀ j, 0 < η j := fun j => by unfold η; positivity
  have hlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose m s hsize he G hdensity hlo hcomp hsum using
    fun j : ℕ => asymptotic_family hb hm (η j) (hη j) (j + 1)
  refine ⟨m, s, G, he, tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (hsize j)) tendsto_id,
    ?_, ?_, ?_⟩
  · have hlow : Tendsto (fun j => (1 : ℝ) - η j) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun j => (hdensity j).le) hlo
  · exact squeeze_zero (fun _ => by positivity) (fun j => (hcomp j).le) hlim
  · let r (j : ℕ) := ((mu (G j) : ℝ) + mu (G j)ᶜ) / ((m j * s j : ℕ) : ℝ)
    have hupper : Tendsto (fun j => (1 / 2 : ℝ) + η j) atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.add hlim
    have hh j : r j ≤ 1 / 2 + η j := by
      have hp : (0 : ℝ) < ((m j * s j : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < m j * s j from (Nat.zero_lt_succ j).trans_le (hsize j))
      exact (div_lt_iff₀ hp).mpr (hsum j) |>.le
    exact (limsup_le_limsup (Eventually.of_forall hh)
      (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => by positivity))
      hupper.isBoundedUnder_le).trans_eq hupper.limsup_eq

def ComplementConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (Fintype.card V : ℝ) - 2 ≤ (mu G : ℝ) + mu Gᶜ

def ExtremalConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ), mu G ≤ t →
    t ≤ Fintype.card V → (edgeCount G : ℝ) ≤ edgeThreshold (Fintype.card V) t

def StressFreenessConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 0 < k → mu G ≤ k →
    GenericStressFree G k

theorem not_complement_conjecture (hb : SourceBaseGraphs) (hm : SourceMatrixObstruction) :
    ¬ ComplementConjecture := by
  intro h
  obtain ⟨m, s, _, _, _, _, G, h₁, h₂, _⟩ := fixed_margin_family hb hm 64
  have hh := h (Fin m × Fin s) G
  simp only [Fintype.card_prod, Fintype.card_fin] at hh
  exact (h₁.trans h₂).not_ge hh

theorem not_extremal_conjecture (hb : SourceBaseGraphs) (hm : SourceMatrixObstruction) :
    ¬ ExtremalConjecture := by
  intro h
  obtain ⟨m, s, t, _, _, ht, G, _, _, hmu, hpos, hgap, _⟩ := fixed_margin_family hb hm 64
  have ht' : t ≤ Fintype.card (Fin m × Fin s) := by simp; omega
  have hh := h (Fin m × Fin s) G t hmu ht'
  simp only [Fintype.card_prod, Fintype.card_fin] at hh
  linarith

theorem not_stress_freeness_conjecture (hb : SourceBaseGraphs) (hm : SourceMatrixObstruction) :
    ¬ StressFreenessConjecture := by
  intro h
  obtain ⟨m, s, t, _, h64, ht, G, _, _, hmu, hpos, _, _, hs⟩ :=
    fixed_margin_family hb hm 64
  have hh := (h (Fin m × Fin s) G t (by omega) hmu).2
  have hempty : {p : (Fin m × Fin s) → Fin t → ℝ | StressSpace G p = ⊥} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have he : StressSpace G p = ⊥ := hp
    have hdim : (stressDim G p : ℝ) = 0 := by simp [stressDim, he]
    exact (hpos.trans (hs p)).ne' hdim
  rw [hempty] at hh
  have hmem := hh (fun _ _ => 0 : (Fin m × Fin s) → Fin t → ℝ)
  simp at hmem

end ColinDeVerdiere

#print axioms ColinDeVerdiere.arnold_dimension
#print axioms ColinDeVerdiere.mu_dimension
#print axioms ColinDeVerdiere.extracted_family
#print axioms ColinDeVerdiere.complement_edges_lt
#print axioms ColinDeVerdiere.stress_dimension
#print axioms ColinDeVerdiere.stress_dimension_real
#print axioms ColinDeVerdiere.fixed_graph_bounds
#print axioms ColinDeVerdiere.fixed_margin_family
#print axioms ColinDeVerdiere.asymptotic_family
#print axioms ColinDeVerdiere.asymptotic_complement
#print axioms ColinDeVerdiere.asymptotic_sequence
#print axioms ColinDeVerdiere.not_complement_conjecture
#print axioms ColinDeVerdiere.not_extremal_conjecture
#print axioms ColinDeVerdiere.not_stress_freeness_conjecture

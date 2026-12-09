import FractionalHadwigerExtrema
import Lax342547Proofs.Construction

/-! Entry point: imports the proved construction, NOT the concept statement.
    No construction hypothesis is left in the exported conclusions.
    The adapter and its imported axiom closure must be kernel checked. -/

namespace FractionalHadwiger

/-- The upstream matching definition is definitionally identical. -/
theorem matching_number_bridge {V : Type} (G : SimpleGraph V) :
    connectedMatchingNumber G = Lax342547.ConnectedMatching.connectedMatchingNumber G := by
  rfl

/-- Use the archive's proof, rather than its axiom-like Lax concept. -/
theorem construction_from_archive : ConstructionStatement := by
  intro L
  obtain ⟨n, hn, G, hα, hcm⟩ :=
    Lax342547Proofs.Construction.arbitrarily_large_small_connected_matching L
  refine ⟨n, hn, G, hα, ?_⟩
  rw [matching_number_bridge]
  exact hcm

/-- Complete joint separation for arbitrarily large orders. -/
theorem final_separation (L : ℕ) :
    ∃ n : ℕ, L ≤ n ∧ 5 ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      fractionalHadwigerNumber G < 26 * (n : ℝ) / 75 + 2 / 3 ∧
      26 * (n : ℝ) / 75 + 2 / 3 < (n : ℝ) / 2 ∧
      (n : ℝ) / 2 ≤ fractionalChromaticNumber G ∧
      fractionalChromaticNumber G ≤ (G.chromaticNumber.toNat : ℝ) :=
  arbitrarily_large_counterexamples construction_from_archive L

/-- Harvey--Wood conjecture (b). -/
theorem not_integral_fractional_hadwiger :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (G.chromaticNumber.toNat : ℝ) ≤ fractionalHadwigerNumber G :=
  disprove_integral_fractional construction_from_archive

/-- Harvey--Wood / Pedersen conjecture (c). -/
theorem not_fully_fractional_hadwiger :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      fractionalChromaticNumber G ≤ fractionalHadwigerNumber G :=
  disprove_fractional_fractional construction_from_archive

/-- The same graphs separate the actual maximum and minimum of the weight problems. -/
theorem final_attained_separation (L : ℕ) :
    ∃ n : ℕ, L ≤ n ∧ ∃ G : SimpleGraph (Fin n), ∃ h f : ℝ,
      IsGreatest (packingValues G) h ∧ IsLeast (coloringValues G) f ∧
      h < f ∧ f ≤ (G.chromaticNumber.toNat : ℝ) := by
  obtain ⟨n, hn, _, G, h₁, h₂, h₃, h₄⟩ := final_separation L
  exact ⟨n, hn, G, _, _, fractional_hadwiger_isGreatest G,
    fractional_chromatic_isLeast G, h₁.trans (h₂.trans_le h₃), h₄⟩

/-- Quantitative separation, with unbounded additive gap. -/
theorem final_additive_gap (L : ℕ) :
    ∃ n : ℕ, L ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      (23 : ℝ) * n / 150 - 2 / 3 <
        fractionalChromaticNumber G - fractionalHadwigerNumber G :=
  additive_gap construction_from_archive L

/-- Quantitative separation, with ratios approaching at least 75/52. -/
theorem final_multiplicative_gap (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 75 / 52)
    (L : ℕ) : ∃ n : ℕ, L ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      c * fractionalHadwigerNumber G < fractionalChromaticNumber G :=
  multiplicative_gap construction_from_archive c hc0 hc L

end FractionalHadwiger

#print axioms FractionalHadwiger.small_member_cover
#print axioms FractionalHadwiger.weighted_bramble_bound
#print axioms FractionalHadwiger.fractional_hadwiger_matching_bound
#print axioms FractionalHadwiger.fractional_chromatic_lower
#print axioms FractionalHadwiger.fractional_chromatic_le_chromatic
#print axioms FractionalHadwiger.fractional_hadwiger_isGreatest
#print axioms FractionalHadwiger.fractional_chromatic_isLeast
#print axioms FractionalHadwiger.matching_number_bridge
#print axioms FractionalHadwiger.construction_from_archive
#print axioms FractionalHadwiger.final_separation
#print axioms FractionalHadwiger.final_attained_separation
#print axioms FractionalHadwiger.not_integral_fractional_hadwiger
#print axioms FractionalHadwiger.not_fully_fractional_hadwiger
#print axioms FractionalHadwiger.final_additive_gap
#print axioms FractionalHadwiger.final_multiplicative_gap

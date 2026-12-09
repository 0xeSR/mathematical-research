import StrongEdgeGraph
import Lax342547Proofs.Construction
import Lax342547Proofs.Upstream.OAI.Combinatorics.HadwigerMatching.MinorBound

namespace StrongEdgeColouring

open Lax342547Proofs.Upstream.OAI
open Lax342547.ConnectedMatching

theorem core_clique_exclusion {n : ℕ} (G : SimpleGraph (Fin n))
    (hm : 100 * connectedMatchingNumber G < n) : ¬ CliqueMinor G (excludedOrder n) := by
  intro h
  have hb := HadwigerMatching.clique_minor_matching_bound
    (show LinearListHadwiger.HasCliqueMinor G (excludedOrder n) from h)
  rw [← Lax342547Proofs.Construction.connectedMatchingNumber_eq] at hb
  have hbr : 3*(excludedOrder n:ℝ) ≤ n + 4*(connectedMatchingNumber G:ℝ) + 2 := by
    simpa using (show (3:ℝ)*(excludedOrder n:ℝ) ≤
      Fintype.card (Fin n) + 4*(connectedMatchingNumber G:ℝ) + 2 by exact_mod_cast hb)
  have hmr : 100*(connectedMatchingNumber G:ℝ) < n := by exact_mod_cast hm
  have hu : (26:ℝ)*n/75+2/3 ≤ (excludedOrder n:ℝ) := by
    have h := Int.le_ceil ((26:ℝ)*n/75+2/3)
    have hnn : (0:ℝ) ≤ (⌈(26:ℝ)*n/75+2/3⌉ : ℝ) := le_trans (by positivity) h
    have hnn' : (0:ℤ) ≤ ⌈(26:ℝ)*n/75+2/3⌉ := by exact_mod_cast hnn
    have hk : (excludedOrder n:ℝ) = (⌈(26:ℝ)*n/75+2/3⌉ : ℝ) := by
      unfold excludedOrder
      exact_mod_cast (Int.toNat_of_nonneg hnn')
    exact hk ▸ h
  linarith

/-- Arbitrarily large graphs refute the proposed simple-graph strong
edge-colouring bound, using the kernel-checked graph construction. -/
theorem arbitrarily_large_counterexamples (N : ℕ) :
    ∃ (n : ℕ) (_ : N ≤ n) (_ : 8 ≤ n) (G : SimpleGraph (Fin n)),
      ¬ CliqueMinor (attach G (100*n)) (excludedOrder n) ∧
      ¬ ∃ q : ℕ, (q:ℝ) ≤ ((excludedOrder n:ℝ)-1/2) * maximumDegree (attach G (100*n)) ∧
        StrongColorable (attach G (100*n)) q := by
  obtain ⟨n,hn,G,hα,hm⟩ :=
    Lax342547Proofs.Construction.arbitrarily_large_small_connected_matching (max N 8)
  exact ⟨n,(le_max_left _ _).trans hn,(le_max_right _ _).trans hn,G,
    strong_bound_fails_on_attachment ((le_max_right _ _).trans hn) G hα (core_clique_exclusion G hm)⟩

end StrongEdgeColouring

#print axioms StrongEdgeColouring.core_clique_exclusion
#print axioms StrongEdgeColouring.arbitrarily_large_counterexamples

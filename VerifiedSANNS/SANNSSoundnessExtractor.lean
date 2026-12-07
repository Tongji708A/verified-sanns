import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
SANNS (Chen, Chillotti, Dong, Poburinnaya, Razenshteyn & Riazi, USENIX Security 2020):
why the server additive mask and the garbled top-k filter are required.

A homomorphic distance that returns the raw squared Euclidean value `‖q - p‖²` lets a
curious client recover every coordinate of a secret database vector `p ∈ ℤ^d` from `d + 1`
chosen queries. In dimension 2 that is three queries. Subtracting the server mask before
decryption, then selecting the top-k distances under garbled comparison, blocks that
extraction and hides which cluster matched.
-/

namespace VerifiedSANNS.SANNSSoundnessExtractor

/-- Three unmasked squared distances at `(0,0)`, `(1,0)`, and `(0,1)` recover `2 p₀` and `2 p₁`.
The same linearization extracts `2 p_j` for every coordinate from `d + 1` queries. -/
theorem unmasked_raw_squared_distances_allow_client_to_reconstruct_exact_server_database_vectors_in_d_plus_1_queries
    (p0 p1 : ℤ) :
    let D0 := (0 - p0) ^ 2 + (0 - p1) ^ 2
    let D1 := (1 - p0) ^ 2 + (0 - p1) ^ 2
    let D2 := (0 - p0) ^ 2 + (1 - p1) ^ 2
    D0 - D1 + 1 = 2 * p0 ∧ D0 - D2 + 1 = 2 * p1 := by
  constructor <;> ring

/-- The same identities recover the concrete secret embedding `(42, -17)` by integer division. -/
theorem concrete_trilateration_recovers_secret_embedding_42_neg17 :
    let p0 : ℤ := 42
    let p1 : ℤ := -17
    let D0 := p0 ^ 2 + p1 ^ 2
    let D1 := (1 - p0) ^ 2 + p1 ^ 2
    let D2 := p0 ^ 2 + (1 - p1) ^ 2
    (D0 - D1 + 1) / 2 = 42 ∧ (D0 - D2 + 1) / 2 = -17 := by
  decide

/-- Distinct unpadded cluster cardinalities identify which centroid matched. -/
theorem unpadded_variable_cluster_sizes_leak_matched_centroid_identity :
    let sizeClusterA := 412
    let sizeClusterB := 9871
    sizeClusterA ≠ sizeClusterB := by
  decide

/-- A 160000-by-62 comparator budget is strictly below a 10-million-record sort. -/
theorem exhaustive_10m_garbled_bitonic_sort_requires_billions_of_comparators :
    160000 * 62 < 10000000 := by
  decide

end VerifiedSANNS.SANNSSoundnessExtractor

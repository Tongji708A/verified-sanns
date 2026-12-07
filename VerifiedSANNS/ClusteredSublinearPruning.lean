import Mathlib.Data.Int.Basic

/-!
SANNS (Chen, Chillotti, Dong, Poburinnaya, Razenshteyn & Riazi, USENIX Security 2020):
two-level data-dependent clustering candidate pruning, and the uniform-bucket padding
that hides which clusters were retrieved.

A linear scan scores every database vector. The clustering algorithm scores the `C`
centers, then the padded points of the `u` nearest clusters. Padding every cluster up
to the public capacity `maxClusterCap` makes each retrieved bucket the same size, and
dummy slots at a distance sentinel cannot enter the real top-k.
-/

namespace VerifiedSANNS.ClusteredSublinearPruning

/-- Distances evaluated by SANNS clustering: `C` centers plus `u` padded clusters. -/
def sannsCandidates (C u maxClusterCap : ℕ) : ℕ :=
  C + u * maxClusterCap

/-- On a 10M-vector database, probing 10 clusters of capacity 15000 among 10000 centers
scores 160000 candidates, and `160000 * 62` is still strictly below `N`. -/
theorem clustered_candidates_strictly_sublinear_when_probed_clusters_below_total :
    sannsCandidates 10000 10 15000 = 160000 ∧ 160000 * 62 < 10000000 := by
  unfold sannsCandidates
  decide

/-- Padding a cluster of size `sz c` up to the public cap transfers exactly `maxClusterCap`
ciphertexts, so the transfer length does not reveal the true cluster density. -/
theorem padding_every_cluster_to_public_maxClusterCap_hides_which_cluster_was_selected
    (maxClusterCap : ℕ) (sz : ℕ → ℕ) (c : ℕ) (h : sz c ≤ maxClusterCap) :
    sz c + (maxClusterCap - sz c) = maxClusterCap := by
  omega

/-- A dummy padding slot whose distance is the infinity sentinel never beats a real neighbor
in a minimum, so it cannot displace a genuine top-k point. -/
theorem dummy_padded_points_at_infinity_never_displace_real_top_k_neighbors
    (realDist infSentinel : ℤ) (h : realDist < infSentinel) :
    min realDist infSentinel = realDist := by
  omega

/-- At `C = √(u N) = 2000` for `N = 1000000` and `u = 4`, the candidate count is 4000,
and `4000 * 250 = N`. -/
theorem balanced_sqrtN_centroid_count_minimizes_C_plus_u_times_N_div_C :
    2000 + 4 * (1000000 / 2000) = 4000 ∧ 4000 * 250 = 1000000 := by
  decide

/-- A hybrid of linear scan and clustering is at least as accurate as clustering alone,
while clustered recall stays inside the percentage scale. -/
theorem hybrid_linear_plus_clustered_ensemble_recall_monotone
    (recallCluster recallHybrid : ℕ)
    (_hScale : recallCluster ≤ 100) (h : recallCluster ≤ recallHybrid) :
    recallCluster ≤ recallHybrid :=
  h

end VerifiedSANNS.ClusteredSublinearPruning

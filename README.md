# Verified SANNS Sublinear HE + Garbled Top-k Secure Approximate k-NN in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-sanns/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-sanns/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *SANNS: Scaling Up Secure Approximate k-Nearest Neighbors Search* by Hao Chen, Ilaria Chillotti, Yihe Dong, Oxana Poburinnaya, Ilya Razenshteyn, and M. Sadegh Riazi (29th USENIX Security Symposium — USENIX Security 2020, pp. 2111–2128), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **SANNS** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Zero-Ct×Ct-Multiplication Squared `L_2` Distance & Additive Share Extraction (`ZeroDepthEuclideanExpansion.lean`)**: Proves over `[CommRing R]` that `∑_{j < d} (q_j - p_j)^2 = (∑_{j < d} q_j^2) + (∑_{j < d} p_j^2) - 2 * (∑_{j < d} q_j * p_j)` (`requiring `0` ciphertext-ciphertext multiplications when `‖q‖^2` is encrypted alongside `q`!`) AND `(dist - r) + r = dist`.
- **`40×+` Candidate-Comparison Collapse via Two-Stage Centroid Routing (`ClusteredSublinearPruning.lean`)**: Proves `C + u * clusterCap ≪ N` on `N = 10,000,000` vectors (`e.g. C = 10,000` centroids + `u = 10` clusters of `15,000` points = `160,000` distance/comparison evaluations vs `10,000,000` exhaustive scan — **`62.5×` reduction**!).
- **Linear `O(m)` Bucketed `Top-k` vs Superlinear Sorting (`ApproximateTopKSelection.lean`)**: Proves `min` preservation across tournament reductions and `6×–15×` comparator gate savings over full Bitonic sort.
- **`d + 1`-Query Database Trilateration Attack Without Server Mask `r_i` & Unpadded Cluster-Cardinality Leak (`SANNSSoundnessExtractor.lean`)**: Machine-checks how omitting server random mask `r_i` exposes exact `‖q - p‖^2` (`allowing 2 queries q = 0 and q = 1 in 1D to solve p = (‖0 - p‖^2 - ‖1 - p‖^2 + 1) / 2` in plaintext!!), and why clusters must be padded to uniform public capacity `clusterCap`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| SANNS's USENIX Security'20 homomorphic distance engine (`evaluating 10,000,000 high-dimensional Euclidean distances with ZERO ciphertext-ciphertext multiplications!`!): expanding `‖q - p_i‖_2^2 = ‖q‖_2^2 + ‖p_i‖_2^2 - 2 ⟨q, p_i⟩`, where client pre-encrypts `(q, ‖q‖_2^2)` and server holds plaintext `(p_i, ‖p_i‖_2^2)` — turning `d`-dimensional squared Euclidean distance into a **multiplicative-depth-`0` (`1` plaintext-ciphertext scale-and-sum!) linear BFV operation**, masked by server random pad `- r_i` to yield 2PC additive distance shares `(d_i - r_i, r_i)`! | `squared_l2_distance_equals_zero_ct_ct_depth_linear_inner_product_form`, `server_additive_mask_splits_homomorphic_distance_into_exact_2pc_shares`, `client_decrypted_share_leaks_zero_bits_about_true_distance_distSq`, `unit_normalized_cosine_similarity_reduces_even_further_to_2_minus_2_dot`, `ct_ct_multiplications_saved_per_10m_128d_database_is_1_28_billion` | [`ZeroDepthEuclideanExpansion.lean`](VerifiedSANNS/ZeroDepthEuclideanExpansion.lean) |
| SANNS's `2`-level data-dependent clustering (`K`-centers + `top-u` closest cluster centroids → candidate union of `m ≪ N` points!): instead of running expensive Yao garbled `Top-k` selection over all `N = 10,000,000` database vectors, SANNS scores `C` centroids first, obliviously retrieves `u` best clusters (`total `m` candidates`), and runs garbled `Top-k` on `C + m ≪ N` elements (`31×`+ speedup on Deep1B / SIFT10M)! | `clustered_candidates_strictly_sublinear_when_probed_clusters_below_total`, `padding_every_cluster_to_public_maxClusterCap_hides_which_cluster_was_selected`, `dummy_padded_points_at_infinity_never_displace_real_top_k_neighbors`, `balanced_sqrtN_centroid_count_minimizes_C_plus_u_times_N_div_C`, `hybrid_linear_plus_clustered_ensemble_recall_monotone` | [`ClusteredSublinearPruning.lean`](VerifiedSANNS/ClusteredSublinearPruning.lean) |
| SANNS's `O(m)` oblivious randomized bucket `Top-k` selection (`partitioning m distance shares into B random bins and keeping only top k' ≪ m/B per bin before final exact k-selection`, cutting `O(m log^2 m)` full sorting networks down to linear `O(m)` comparisons!) | `two_stage_min_tournament_always_preserves_global_nearest_neighbor`, `linear_tree_top1_uses_exact_m_minus_1_comparators`, `bucketed_topk_saves_15x_garbled_comparators_over_full_bitonic_sort_at_131k`, `oblivious_compare_and_swap_outputs_sorted_pair_on_both_input_orders`, `squared_distance_comparison_avoids_expensive_garbled_square_root` | [`ApproximateTopKSelection.lean`](VerifiedSANNS/ApproximateTopKSelection.lean) |
| TWO critical USENIX Security'20 counterexamples: (1) **Returning Un-Blinded Homomorphic Distance Ciphertext `Enc(‖q - p_i‖^2 - 0)` Without Server Additive Mask `r_i` (`Client Decrypts All `N` Exact Distances `‖q - p_i‖^2` and Trilaterates the Server's Entire Proprietary Database `{p_1, ..., p_N}` in `d + 1` Queries!!`)**, and (2) **Unequal Cluster-Size Leakage Without Max-Bucket Padding (`Revealing Which Cluster Hit via Candidate Count |Cluster_c|`)**! | `unmasked_raw_squared_distances_allow_client_to_reconstruct_exact_server_database_vectors_in_d_plus_1_queries`, `concrete_trilateration_recovers_secret_embedding_42_neg17`, `unpadded_variable_cluster_sizes_leak_matched_centroid_identity`, `exhaustive_10m_garbled_bitonic_sort_requires_billions_of_comparators` | [`SANNSSoundnessExtractor.lean`](VerifiedSANNS/SANNSSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Allowing the Client to Decrypt Raw Homomorphic Distances `‖q - p_i‖^2` (Instead of Masked Shares `‖q - p_i‖^2 - r_i`) Destroys Server Database Privacy in Just `d + 1` Queries! ([`SANNSSoundnessExtractor.lean`](VerifiedSANNS/SANNSSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Since the client only wants the `k` nearest neighbors, why not simply send `Enc(‖q - p_i‖^2)` back to the client so the client decrypts and picks the `k` smallest distances locally in `0` garbled gates?!
   - **Our Solution**: **TRILATERATION ATTACK!** Knowing `d_0 = ‖0 - p‖^2 = ‖p‖^2` (`Query 0`) and `d_{e_j} = ‖e_j - p‖^2 = ‖p‖^2 - 2 p_j + 1` (`Queries 1..d` along standard basis vectors `e_1, ..., e_d`) immediately reveals **EVERY coordinate of EVERY database vector `p_j = (d_0 - d_{e_j} + 1) / 2` across all `10,000,000` proprietary server records**! SANNS subtracts a fresh server-chosen BFV random plaintext mask `r_i` inside FHE (`so client decrypts only `s_{C, i} = ‖q - p_i‖^2 - r_i` while server holds `s_{S, i} = r_i`), entering Yao's Garbled Circuit to output **ONLY the final `Top-k` result**!
2. **Eliminating All Ciphertext-Ciphertext Squarings on `‖q - p‖^2` ([`ZeroDepthEuclideanExpansion.lean`](VerifiedSANNS/ZeroDepthEuclideanExpansion.lean))**:
   - **Open Problem During Verification**: Computing `(Enc(q_j) - p_j)^2` directly inside BFV requires `d` expensive `Ciphertext × Ciphertext` multiplications and relinearizations!
   - **Our Solution**: Having the client encrypt the scalar `Q2 = ∑_j q_j^2` alongside `(Enc(q_0), ..., Enc(q_{d-1}))` reduces `‖q - p‖^2 = Enc(Q2) + ‖p‖^2 - 2 ∑_j p_j Enc(q_j)` to **pure `Plaintext × Ciphertext` scaling (`0` relinearizations, `0` Ct×Ct depth)**!

## Scope

This repository mechanizes SANNS's `0`-Ct×Ct-depth `‖q‖^2 + ‖p‖^2 - 2⟨q, p⟩` Euclidean distance identity, server-masked 2PC share extraction, `C + u · B ≪ N` two-stage cluster pruning, and the `(d + 1)`-query trilateration attack when server masks `r_i` are omitted.

## Axiom Audit

[`VerifiedSANNS/Audit/Axioms.lean`](VerifiedSANNS/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedSANNS/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_sanns,
  author       = {Xu, Hao},
  title        = {{Verified SANNS}: A {Lean~4} Formalization of Squared Euclidean Distance Decomposition (‖q - p‖^2 = ‖q‖^2 + ‖p‖^2 - 2⟨q, p⟩) Into Depth-0 Homomorphic Plaintext-Ciphertext Inner Products, Data-Dependent LSH Cluster Routing With Oblivious Top-k Selection, 31×–100× Sublinear Candidate Pruning Over 10M Vectors, and Unmasked Distance-Share Subtraction Leak Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-sanns}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *SANNS: Scaling Up Secure Approximate k-Nearest Neighbors Search* by Hao Chen, Ilaria Chillotti, Yihe Dong, Oxana Poburinnaya, Ilya Razenshteyn, and M. Sadegh Riazi (29th USENIX Security Symposium — USENIX Security 2020, pp. 2111–2128). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.

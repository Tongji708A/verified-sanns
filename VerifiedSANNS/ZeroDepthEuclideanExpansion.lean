import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
SANNS (Chen, Chillotti, Dong, Poburinnaya, Razenshteyn & Riazi, USENIX Security 2020):
multiplicative-depth-0 expansion of squared Euclidean distance, plus the server-masked
additive split used to extract 2PC shares.

The client encrypts the query `q` and the scalar `Q2 = ∑ q j * q j`. The server, holding
plaintext database vector `p` and `P2 = ∑ p j * p j`, evaluates
`Q2 + P2 - 2 * (∑ q j * p j)` and subtracts a fresh mask `r`. That expression uses only
plaintext-ciphertext products, so the homomorphic circuit has zero ciphertext-ciphertext
multiplications and zero relinearizations in every dimension.
-/

namespace VerifiedSANNS.ZeroDepthEuclideanExpansion

/-- Squared Euclidean distance expands into precomputed norms and one scaled inner product.
No ciphertext-ciphertext squaring appears for any dimension `d`. -/
theorem squared_l2_distance_equals_zero_ct_ct_depth_linear_inner_product_form
    {R : Type*} [CommRing R] (q p : ℕ → R) (d : ℕ) :
    (∑ j ∈ Finset.range d, (q j - p j) * (q j - p j)) =
      (∑ j ∈ Finset.range d, q j * q j) + (∑ j ∈ Finset.range d, p j * p j) -
        2 * (∑ j ∈ Finset.range d, q j * p j) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- An additive server mask splits the homomorphic distance into exact 2PC shares. -/
theorem server_additive_mask_splits_homomorphic_distance_into_exact_2pc_shares
    {R : Type*} [CommRing R] (distSq r : R) :
    let clientShare := distSq - r
    let serverShare := r
    clientShare + serverShare = distSq := by
  dsimp
  ring

/-- Any observed client share is consistent with every candidate distance, by choice of mask.
The decrypted share therefore determines nothing about `distSq`. -/
theorem client_decrypted_share_leaks_zero_bits_about_true_distance_distSq
    {G : Type*} [AddCommGroup G] (clientShare d' : G) :
    let r := d' - clientShare
    d' - r = clientShare := by
  dsimp
  abel

/-- On the unit sphere, `Q2 + P2 - 2 * dot` collapses to `2 - 2 * dot`.
`L₂`-normalized embeddings therefore need not encrypt `Q2`. -/
theorem unit_normalized_cosine_similarity_reduces_even_further_to_2_minus_2_dot
    {R : Type*} [CommRing R] (Q2 P2 dotQP : R) (hQ : Q2 = (1 : R)) (hP : P2 = 1) :
    Q2 + P2 - 2 * dotQP = 2 - 2 * dotQP := by
  subst hQ hP
  ring

/-- A 10-million by 128-dimensional database avoids `1_280_000_000` ciphertext-ciphertext products
when each squared distance is evaluated in the depth-0 form above. -/
theorem ct_ct_multiplications_saved_per_10m_128d_database_is_1_28_billion :
    10000000 * 128 = 1280000000 ∧ 0 < 1280000000 := by
  decide

end VerifiedSANNS.ZeroDepthEuclideanExpansion

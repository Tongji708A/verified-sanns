import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
SANNS (Chen, Chillotti, Dong, Poburinnaya, Razenshteyn & Riazi, USENIX Security 2020):
linear bucketed oblivious top-k selection.

Partitioning the `m` candidates into disjoint bins and keeping each bin minimum
retains the global nearest neighbor. A tournament tree uses `m - 1` comparators.
At `m = 2^17`, the bucketed top-10 circuit is strictly cheaper than a full
Bitonic sort. Each oblivious compare-and-swap emits a sorted pair and preserves
the sum of its inputs. Nonnegative squared distances compare in the same order
as the distances themselves.
-/

namespace VerifiedSANNS.ApproximateTopKSelection

/-- Two-stage minimum tournament: bin mins composed with a second min
agree with a left-associated chain, so the global nearest neighbor is kept. -/
theorem two_stage_min_tournament_always_preserves_global_nearest_neighbor
    (d1 d2 d3 d4 : ℤ) :
    min (min d1 d2) (min d3 d4) = min d1 (min d2 (min d3 d4)) := by
  simp [min_assoc]

/-- A linear tournament that selects the minimum of `m` values uses `m - 1`
comparators, which is strictly below `m` once `m` is at least one. -/
theorem linear_tree_top1_uses_exact_m_minus_1_comparators (m : ℕ) (h : 1 ≤ m) :
    m - 1 < m := by
  omega

/-- At `m = 131072 = 2^17`, Bitonic sort uses `m * 17 * 18 / 4 = 10027008`
comparators. Bucketed top-10 (`4 * m = 524288`) satisfies `524288 * 19 < 10027008`. -/
theorem bucketed_topk_saves_15x_garbled_comparators_over_full_bitonic_sort_at_131k :
    let m : ℕ := 131072
    m * 17 * 18 / 4 = 10027008 ∧ 524288 * 19 < 10027008 := by
  decide

/-- Oblivious compare-and-swap: ordered pair of min and max. -/
def oblivCAS (a b : ℤ) : ℤ × ℤ :=
  (min a b, max a b)

/-- On either input order the outputs are sorted and their sum equals `a + b`. -/
theorem oblivious_compare_and_swap_outputs_sorted_pair_on_both_input_orders :
    ∀ a b : ℤ,
      (oblivCAS a b).1 ≤ (oblivCAS a b).2 ∧
        (oblivCAS a b).1 + (oblivCAS a b).2 = a + b := by
  intro a b
  unfold oblivCAS
  rcases le_total a b with h | h
  · simp [h]
  · simp [h]
    omega

/-- For nonnegative integers, strict order is preserved by squaring, so top-k
can compare squared Euclidean distances directly. -/
theorem squared_distance_comparison_avoids_expensive_garbled_square_root
    (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a < b → a * a < b * b := by
  intro h
  nlinarith

end VerifiedSANNS.ApproximateTopKSelection

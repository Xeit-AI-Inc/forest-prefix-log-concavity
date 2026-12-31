import FPL.Sparse.Counts

/-!
# 1.2: what a rank below the cutoff gives

`k ≥ 1` below the cutoff gives `3k+2 ≤ 2α`, `α ≥ 3`, `k+2 ≤ α` and `i_{k-1}, i_k, i_{k+1} > 0`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL

variable {V : Type} [Fintype V]

/-- **[1.2] Ranks below the cutoff.** If `k ≥ 1` is below the cutoff `⌊(2α+1)/3⌋` of a finite graph, then
`3k+2 ≤ 2α`, `α ≥ 3`, `k+2 ≤ α`, and `i_{k-1}, i_k, i_{k+1} > 0`. -/
theorem rank_below_cutoff (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (h : k < cutoff G) :
    3 * k + 2 ≤ 2 * alpha G ∧ 3 ≤ alpha G ∧ k + 2 ≤ alpha G ∧
      0 < cnt G (k - 1) ∧ 0 < cnt G k ∧ 0 < cnt G (k + 1) :=
  Sparse.s1_1 G k hk h

end FPL

#print axioms FPL.rank_below_cutoff

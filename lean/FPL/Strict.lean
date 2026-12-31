import FPL.Bridge

/-!
# 1.1 and 1.B in the words of Mathlib

`FPL.Bridge.theoremS_strict_ncard` is 1.1, in every universe, with no definition of the project in it; it is 8.2
(`FPL.theoremS_strict`, `FPL/Proof.lean`) carried along an isomorphism.  `FPL.Bridge.barrier_strict_ncard` is the corollary 1.B: strict log-concavity
at every ascent.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL

namespace Bridge

universe u

/-- **[1.1] Theorem S.**  In a finite graph without cycles, for `1 ≤ k < ⌊(2α+1)/3⌋`, the
numbers of independent sets with `k-1`, `k`, `k+1` vertices satisfy `i_{k-1} i_{k+1} < i_k²`.
(S is claimed, not established.) -/
theorem theoremS_strict_ncard {V : Type u} [Finite V] (G : SimpleGraph V) (hG : G.IsAcyclic) (k : ℕ) (h1 : 1 ≤ k)
    (h2 : k < (2 * G.indepNum + 1) / 3) :
    (G.indepSetSet (k - 1)).ncard * (G.indepSetSet (k + 1)).ncard < (G.indepSetSet k).ncard ^ 2 := by
  obtain ⟨n, H, ⟨φ⟩⟩ := exists_iso_fin G
  have hH : H.IsAcyclic := φ.isAcyclic_iff.2 hG
  have hc : k < cutoff H := by rwa [cutoff_eq, indepNum_iso φ]
  have := FPL.theoremS_strict (Fin n) H hH k h1 hc
  simpa only [cnt_eq_ncard, ncard_indepSetSet_iso φ] using this

/-- **[1.B] Corollary: strict log-concavity at every ascent.**  If `i_{k+1} > i_k` in a finite forest (`k ≥ 1`), then
`i_{k-1} i_{k+1} < i_k²`: an ascent lies below the cutoff, since from the cutoff on the sequence does not increase
(`tail_mathlib`, no hypothesis).  This is the barrier condition of the source of the problem (its Conjecture 6.2, there
with `≤`), for forests of every order.  (Derived from 1.1; S is claimed, not established.) -/
theorem barrier_strict_ncard {V : Type u} [Finite V] (G : SimpleGraph V) (hG : G.IsAcyclic) (k : ℕ) (h1 : 1 ≤ k)
    (hup : (G.indepSetSet k).ncard < (G.indepSetSet (k + 1)).ncard) :
    (G.indepSetSet (k - 1)).ncard * (G.indepSetSet (k + 1)).ncard < (G.indepSetSet k).ncard ^ 2 := by
  refine theoremS_strict_ncard G hG k h1 ?_
  by_contra hc
  exact absurd (tail_mathlib G hG k (not_lt.1 hc)) (not_le.2 hup)

end Bridge

end FPL

#print axioms FPL.theoremS_strict
#print axioms FPL.Bridge.theoremS_strict_ncard
#print axioms FPL.Bridge.barrier_strict_ncard

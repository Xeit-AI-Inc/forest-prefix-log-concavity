import FPL.Tail

/-!
# A weaker form of 1.1, and what it gives

Statement 1.1 is strict at every rank: `FPL.theoremS_strict` (`FPL/Proof.lean`), in the words of Mathlib
`FPL.Bridge.theoremS_strict_ncard` (`FPL/Strict.lean`).  `FPL.TheoremS` is the older form, weaker than 1.1: `≤` for
`k ≤ 5` and `<` from `k = 6` on.  It is kept word for word; 1.1 gives it (`FPL.theoremS`), and it gives unimodality.

S is claimed, not established.
-/

open scoped Classical

namespace FPL

/-- **A weaker form of Theorem S** (1.1 is strict at every rank). For every finite forest and every `1 ≤ k < ⌊(2α+1)/3⌋`:
`i_{k-1} i_{k+1} ≤ i_k²`, strictly if `k ≥ 6`. -/
def TheoremS : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsAcyclic → ∀ k : ℕ, 1 ≤ k → k < cutoff G →
    cnt G (k - 1) * cnt G (k + 1) ≤ cnt G k ^ 2 ∧ (6 ≤ k → cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2)

/-- **[1, remark] Theorem S gives unimodality.** A conditional statement: *if* `TheoremS` holds, the independence
sequence of every finite forest is unimodal. -/
theorem unimodal_of_theoremS (h : TheoremS) (V : Type) [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ p, (∀ j < p, cnt G j ≤ cnt G (j + 1)) ∧ (∀ j, p ≤ j → cnt G (j + 1) ≤ cnt G j) :=
  unimodal_of_prefix_logConcave hG fun k hk hc => (h V G hG k hk hc).1

end FPL

#print axioms FPL.unimodal_of_theoremS

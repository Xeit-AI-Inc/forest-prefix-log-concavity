import FPL.Width.Telescoped

/-!
# 5.3: width

For every forest with a vertex, `0 < λ ≤ 1/4` and every `A` in class L: `Var m ≤ X`.  The proof is
`FPL.Width.width` (`FPL/Width/Telescoped.lean`); it ends with the telescoping lemma 3.6.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Width

variable {V : Type} [Fintype V]

/-- **[5.3] Width.** For every forest with at least one vertex, `0 < l ≤ 1/4` and every `A` in class L:
`Var m ≤ X = E m`. -/
theorem var_free_le_mean_free (G : SimpleGraph V) (hG : G.IsAcyclic) (hn : 0 < Fintype.card V) {l : ℝ}
    (hl : 0 < l) (hl' : l ≤ 1 / 4) (A : Finset V) (hA : ClassL G A) :
    var (hc G l) (fun T => (mA G A T : ℝ)) ≤ XA G l A :=
  width G hG hn hl hl' A hA

end FPL.Width

#print axioms FPL.Width.var_free_le_mean_free

import FPL.Size.S9Final

/-!
# 5.7: the size potential

(I1) to (I3) give `E|S| + ϰ̄ ∑_{v ∈ A} p_v ≥ (2/3)|A|`.  5.8 (the size bound, from 5.7) is
`FPL.Size.size_formula` in `FPL/Size/Formula.lean`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Size

variable {V : Type} [Fintype V]

/-- **[5.7] Size potential.** If the functions `fa, fb` with `fa 0 ≤ 0`, `fb 0 ≤ 0` and the number `ϰ ≥ 0` satisfy
(I1), (I2), (I3) at the activity `l` (`SizeOK`), then `E|S| + ϰ ∑_{v ∈ A} p_v ≥ (2/3)|A|` for every forest and
every independent `A`. -/
theorem mean_ge_of_potential {l vk : ℝ} (hl : 0 < l) (hk : 0 ≤ vk) (fa fb : ℝ → ℝ) (ha : fa 0 ≤ 0)
    (hb : fb 0 ≤ 0) (h : SizeOK l vk fa fb) (G : SimpleGraph V) (hG : G.IsAcyclic) (A : Finset V)
    (hA : IsInd G A) : 2 / 3 * (A.card : ℝ) ≤ meanS G l + vk * ∑ v ∈ A, pv G l v :=
  s9_1 hl hk fa fb ha hb h G hG A hA

end FPL.Size

#print axioms FPL.Size.mean_ge_of_potential

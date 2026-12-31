import FPL.Disp.Joint.Main
import FPL.Vac.Dense.Closed

/-!
# 8.C(i): Case 5 with V at least 40

`1/4 ≤ λ ≤ 271/100` and `V ≥ 40` give strict log-concavity at `k`, by the coin step 6.4 (dense).  Below `V = 40` Case 5
is `FPL.Case5.separate` and `FPL.Case5.mixed`, and all of Case 5 is `FPL.Case5.all` (`FPL/Case5/Lines.lean`).

S is claimed, not established.
-/

open Finset
open scoped Classical
namespace FPL.Case5
open FPL
variable {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ} {l : ℝ} {A : Finset V}

/-- **[8.C](i)** `1/4 ≤ λ ≤ 271/100` and `V ≥ 40`: strict log-concavity at `k`.
Case 5 with `V ≥ 40`: nothing open. -/
theorem large (S : Sit G k l A) (h4 : 1 / 4 ≤ l) (h : l ≤ 271 / 100) (hV : 40 ≤ VA G l A) :
    cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 :=
  Vac.large_dense S h4 h hV (FPL.Disp.joint_fifth G S.ac S.card_pos h4 h A S.hv)

end FPL.Case5
#print axioms FPL.Case5.large

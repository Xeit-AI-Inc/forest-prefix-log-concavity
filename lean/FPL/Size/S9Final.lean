import FPL.Size.S9
import FPL.HardCore.Rooting
import FPL.HardCore.Subtree

/-!
# 5.7: the size inequality

5.7 as stated: the facts 3.1(b), (c) and the choice of roots put into `s9_1_core`.

S is claimed, not established.
-/

open FPL.HardCore
open Finset
open scoped Classical

namespace FPL.Size

variable {V : Type} [Fintype V]

/-- The size bound behind 5.8, for data `fa`, `fb` that satisfy `SizeOK`. -/
theorem s9_1 {l vk : ℝ} (hl : 0 < l) (hk : 0 ≤ vk) (fa fb : ℝ → ℝ) (ha : fa 0 ≤ 0) (hb : fb 0 ≤ 0)
    (h : SizeOK l vk fa fb) (G : SimpleGraph V) (hG : G.IsAcyclic) (A : Finset V) (hA : IsInd G A) :
    2 / 3 * (A.card : ℝ) ≤ meanS G l + vk * ∑ v ∈ A, pv G l v := by
  obtain ⟨R, -⟩ := s2_rooting G hG (fun c => c.exists_rep.choose) fun c => c.exists_rep.choose_spec
  refine S9.s9_1_core hl fa fb ha hb h R (fun v => (rho_r_bounds G R hl v).1) (fun v => ?_) A hA
  obtain ⟨a, -, b, c, -, d⟩ := marginal_eq G R hl v
  exact ⟨a, b, c, d⟩

end FPL.Size

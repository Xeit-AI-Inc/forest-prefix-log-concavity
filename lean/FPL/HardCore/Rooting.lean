import FPL.Setting
import FPL.HardCore.Core.Rooting

/-!
# 3.1: the choice of roots

Every forest has a rooting (the proof is `FPL.HardCore.Core.exists_rooting`).

S is claimed, not established.
-/

namespace FPL.HardCore

/-- Roots can be chosen freely, one in every component. -/
theorem s2_rooting {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) (o : G.ConnectedComponent → V)
    (ho : ∀ c, G.connectedComponentMk (o c) = c) :
    ∃ R : Rooting G, ∀ v, R.isRoot v ↔ v = o (G.connectedComponentMk v) :=
  Core.exists_rooting G hG o ho

end FPL.HardCore

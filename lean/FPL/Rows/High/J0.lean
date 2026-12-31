import FPL.Rows.High.Check
/-! Activities 1.21 to 1.31, the joint budget (M) of 5.6(b); region W >= 3, V < 6.
Rows found by linear programming (floating point), written as (Xb, 0, v, J, A, Lambda); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def j0_0 : Row := ⟨7.0352, 0, 11.3176, 11.9767, 0.157251, (-0.127864)⟩
def j0_1 : Row := ⟨10.5418, 0, 24.5097, 30.7818, 0.192245, (-0.304678)⟩
def j0_2 : Row := ⟨15.669, 0, 61.4104, 139.712, 0.180041, (-0.491464)⟩
def j0_3 : Row := ⟨24.4402, 0, 168.611, 1143.76, 0.234129, (-0.548168)⟩
theorem vj0_0 : rowOK (joint) ⟨3, 0, 6⟩ (121/100) (131/100) 0 j0_0 = true := by decide +kernel
theorem vj0_1 : rowOK (joint) ⟨3, 0, 6⟩ (121/100) (131/100) j0_0.Xb j0_1 = true := by decide +kernel
theorem vj0_2 : rowOK (joint) ⟨3, 0, 6⟩ (121/100) (131/100) j0_1.Xb j0_2 = true := by decide +kernel
theorem vj0_3 : rowOK (joint) ⟨3, 0, 6⟩ (121/100) (131/100) j0_2.Xb j0_3 = true := by decide +kernel
def j0 : Block := ⟨121/100, 131/100, ⟨3, 0, 6⟩, joint, [j0_0, j0_1, j0_2, j0_3]⟩
theorem ok_j0 : j0.ok = true :=
  block_ok (by decide +kernel) (rows_cons vj0_0 (rows_cons vj0_1 (rows_cons vj0_2 (rows_cons vj0_3 ((rows_end (by decide +kernel)))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_j0

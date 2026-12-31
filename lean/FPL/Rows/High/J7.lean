import FPL.Rows.High.Check
/-! Activities 1.9 to 1.95, the joint budget (M) of 5.6(b); region W >= 3, V < 6.
Rows found by linear programming (floating point), written as (Xb, 0, v, J, A, Lambda); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def j7_0 : Row := ⟨8.09446, 0, 11.7848, 18.1473, 0.0366265, (-0.0100251)⟩
def j7_1 : Row := ⟨8.21686, 0, 12.9272, 25.1197, 0.0455885, (-0.103531)⟩
def j7_2 : Row := ⟨8.99885, 0, 14.1293, 32.9207, 0.0979469, (-0.255418)⟩
def j7_3 : Row := ⟨11.7526, 0, 22.0236, 53.1463, 0.115663, (-0.251021)⟩
def j7_4 : Row := ⟨18.065, 0, 55.4746, 234.053, 0.180965, (-0.464062)⟩
def j7_5 : Row := ⟨26.777, 0, 152.716, 1630.27, 0.180376, (-0.278562)⟩
theorem vj7_0 : rowOK (joint) ⟨3, 0, 6⟩ (190/100) (195/100) 0 j7_0 = true := by decide +kernel
theorem vj7_1 : rowOK (joint) ⟨3, 0, 6⟩ (190/100) (195/100) j7_0.Xb j7_1 = true := by decide +kernel
theorem vj7_2 : rowOK (joint) ⟨3, 0, 6⟩ (190/100) (195/100) j7_1.Xb j7_2 = true := by decide +kernel
theorem vj7_3 : rowOK (joint) ⟨3, 0, 6⟩ (190/100) (195/100) j7_2.Xb j7_3 = true := by decide +kernel
theorem vj7_4 : rowOK (joint) ⟨3, 0, 6⟩ (190/100) (195/100) j7_3.Xb j7_4 = true := by decide +kernel
theorem vj7_5 : rowOK (joint) ⟨3, 0, 6⟩ (190/100) (195/100) j7_4.Xb j7_5 = true := by decide +kernel
def j7 : Block := ⟨190/100, 195/100, ⟨3, 0, 6⟩, joint, [j7_0, j7_1, j7_2, j7_3, j7_4, j7_5]⟩
theorem ok_j7 : j7.ok = true :=
  block_ok (by decide +kernel) (rows_cons vj7_0 (rows_cons vj7_1 (rows_cons vj7_2 (rows_cons vj7_3 (rows_cons vj7_4 (rows_cons vj7_5 ((rows_end (by decide +kernel)))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_j7

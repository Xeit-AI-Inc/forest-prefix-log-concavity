import FPL.Rows.High.Check
/-! Activities 1.31 to 1.41, the joint budget (M) of 5.6(b); region W >= 3, V < 6.
Rows found by linear programming (floating point), written as (Xb, 0, v, J, A, Lambda); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def j1_0 : Row := ⟨5.6886, 0, 9.14224, 12.2983, 0.229968, (-0.202985)⟩
def j1_1 : Row := ⟨7.07039, 0, 10.8859, 11.8444, 0.134298, (-0.0844185)⟩
def j1_2 : Row := ⟨10.7201, 0, 23.6746, 29.461, 0.178981, (-0.318951)⟩
def j1_3 : Row := ⟨15.8922, 0, 56.8787, 161.231, 0.190363, (-0.397616)⟩
def j1_4 : Row := ⟨24.7154, 0, 164.809, 982.272, 0.220814, (-0.599652)⟩
theorem vj1_0 : rowOK (joint) ⟨3, 0, 6⟩ (131/100) (141/100) 0 j1_0 = true := by decide +kernel
theorem vj1_1 : rowOK (joint) ⟨3, 0, 6⟩ (131/100) (141/100) j1_0.Xb j1_1 = true := by decide +kernel
theorem vj1_2 : rowOK (joint) ⟨3, 0, 6⟩ (131/100) (141/100) j1_1.Xb j1_2 = true := by decide +kernel
theorem vj1_3 : rowOK (joint) ⟨3, 0, 6⟩ (131/100) (141/100) j1_2.Xb j1_3 = true := by decide +kernel
theorem vj1_4 : rowOK (joint) ⟨3, 0, 6⟩ (131/100) (141/100) j1_3.Xb j1_4 = true := by decide +kernel
def j1 : Block := ⟨131/100, 141/100, ⟨3, 0, 6⟩, joint, [j1_0, j1_1, j1_2, j1_3, j1_4]⟩
theorem ok_j1 : j1.ok = true :=
  block_ok (by decide +kernel) (rows_cons vj1_0 (rows_cons vj1_1 (rows_cons vj1_2 (rows_cons vj1_3 (rows_cons vj1_4 ((rows_end (by decide +kernel))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_j1

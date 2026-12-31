import FPL.Rows.High.Check
/-! Activities 1.61 to 1.7, the joint budget (M) of 5.6(b); region W >= 3, V < 6.
Rows found by linear programming (floating point), written as (Xb, 0, v, J, A, Lambda); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def j4_0 : Row := ⟨5.54982, 0, 6.42688, 8.52864, 0.158458, (-0.1192)⟩
def j4_1 : Row := ⟨5.92808, 0, 7.71061, 11.9444, 0.201, (-0.220761)⟩
def j4_2 : Row := ⟨6.50579, 0, 9.43314, 13.4428, 0.146782, (-0.147285)⟩
def j4_3 : Row := ⟨8.53968, 0, 12.6298, 18.9502, 0.141995, (-0.214382)⟩
def j4_4 : Row := ⟨12.6742, 0, 28.4631, 57.092, 0.168347, (-0.464623)⟩
def j4_5 : Row := ⟨20.4584, 0, 82.6205, 213.75, 0.177118, (-0.479304)⟩
def j4_6 : Row := ⟨25.7295, 0, 203.028, 3273.86, 0.0826111, (-0.4342)⟩
theorem vj4_0 : rowOK (joint) ⟨3, 0, 6⟩ (161/100) (170/100) 0 j4_0 = true := by decide +kernel
theorem vj4_1 : rowOK (joint) ⟨3, 0, 6⟩ (161/100) (170/100) j4_0.Xb j4_1 = true := by decide +kernel
theorem vj4_2 : rowOK (joint) ⟨3, 0, 6⟩ (161/100) (170/100) j4_1.Xb j4_2 = true := by decide +kernel
theorem vj4_3 : rowOK (joint) ⟨3, 0, 6⟩ (161/100) (170/100) j4_2.Xb j4_3 = true := by decide +kernel
theorem vj4_4 : rowOK (joint) ⟨3, 0, 6⟩ (161/100) (170/100) j4_3.Xb j4_4 = true := by decide +kernel
theorem vj4_5 : rowOK (joint) ⟨3, 0, 6⟩ (161/100) (170/100) j4_4.Xb j4_5 = true := by decide +kernel
theorem vj4_6 : rowOK (joint) ⟨3, 0, 6⟩ (161/100) (170/100) j4_5.Xb j4_6 = true := by decide +kernel
def j4 : Block := ⟨161/100, 170/100, ⟨3, 0, 6⟩, joint, [j4_0, j4_1, j4_2, j4_3, j4_4, j4_5, j4_6]⟩
theorem ok_j4 : j4.ok = true :=
  block_ok (by decide +kernel) (rows_cons vj4_0 (rows_cons vj4_1 (rows_cons vj4_2 (rows_cons vj4_3 (rows_cons vj4_4 (rows_cons vj4_5 (rows_cons vj4_6 ((rows_end (by decide +kernel))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_j4

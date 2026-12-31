import FPL.Rows.High.Check
/-! Activities 1.51 to 1.61, the joint budget (M) of 5.6(b); region W >= 3, V < 6.
Rows found by linear programming (floating point), written as (Xb, 0, v, J, A, Lambda); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def j3_0 : Row := ⟨5.29415, 0, 6.49538, 8.53268, 0.16663, (-0.114481)⟩
def j3_1 : Row := ⟨5.9856, 0, 8.39359, 12.7928, 0.221382, (-0.260996)⟩
def j3_2 : Row := ⟨8.15639, 0, 12.2726, 16.0956, 0.158781, (-0.206354)⟩
def j3_3 : Row := ⟨12.0851, 0, 27.3775, 48.8039, 0.172827, (-0.444854)⟩
def j3_4 : Row := ⟨19.5062, 0, 78.9754, 252.693, 0.200177, (-0.476961)⟩
def j3_5 : Row := ⟨25.3868, 0, 195.893, 4583.39, 0.134906, (-0.490066)⟩
theorem vj3_0 : rowOK (joint) ⟨3, 0, 6⟩ (151/100) (161/100) 0 j3_0 = true := by decide +kernel
theorem vj3_1 : rowOK (joint) ⟨3, 0, 6⟩ (151/100) (161/100) j3_0.Xb j3_1 = true := by decide +kernel
theorem vj3_2 : rowOK (joint) ⟨3, 0, 6⟩ (151/100) (161/100) j3_1.Xb j3_2 = true := by decide +kernel
theorem vj3_3 : rowOK (joint) ⟨3, 0, 6⟩ (151/100) (161/100) j3_2.Xb j3_3 = true := by decide +kernel
theorem vj3_4 : rowOK (joint) ⟨3, 0, 6⟩ (151/100) (161/100) j3_3.Xb j3_4 = true := by decide +kernel
theorem vj3_5 : rowOK (joint) ⟨3, 0, 6⟩ (151/100) (161/100) j3_4.Xb j3_5 = true := by decide +kernel
def j3 : Block := ⟨151/100, 161/100, ⟨3, 0, 6⟩, joint, [j3_0, j3_1, j3_2, j3_3, j3_4, j3_5]⟩
theorem ok_j3 : j3.ok = true :=
  block_ok (by decide +kernel) (rows_cons vj3_0 (rows_cons vj3_1 (rows_cons vj3_2 (rows_cons vj3_3 (rows_cons vj3_4 (rows_cons vj3_5 ((rows_end (by decide +kernel)))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_j3

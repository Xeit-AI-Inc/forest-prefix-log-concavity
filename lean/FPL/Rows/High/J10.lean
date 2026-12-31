import FPL.Rows.High.Check
/-! Activities 2.1 to 2.3, the joint budget (M) of 5.6(b); region W >= 3, V < 6.
Rows found by linear programming (floating point), written as (Xb, 0, v, J, A, Lambda); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def j10_0 : Row := ⟨11.5317, 0, 26.5178, 116.496, 0.016044, (-0.208017)⟩
def j10_1 : Row := ⟨12.7831, 0, 30.3239, 178.809, 0.0753673, (-0.405557)⟩
def j10_2 : Row := ⟨15.0228, 0, 39.561, 232.839, 0.0475062, (-0.137659)⟩
def j10_3 : Row := ⟨20.0867, 0, 68.1295, 911.366, 0.142195, (-0.468051)⟩
def j10_4 : Row := ⟨28.4088, 0, 162.635, 3623.6, 0.148024, (-0.318314)⟩
theorem vj10_0 : rowOK (joint) ⟨3, 0, 6⟩ (210/100) (230/100) 0 j10_0 = true := by decide +kernel
theorem vj10_1 : rowOK (joint) ⟨3, 0, 6⟩ (210/100) (230/100) j10_0.Xb j10_1 = true := by decide +kernel
theorem vj10_2 : rowOK (joint) ⟨3, 0, 6⟩ (210/100) (230/100) j10_1.Xb j10_2 = true := by decide +kernel
theorem vj10_3 : rowOK (joint) ⟨3, 0, 6⟩ (210/100) (230/100) j10_2.Xb j10_3 = true := by decide +kernel
theorem vj10_4 : rowOK (joint) ⟨3, 0, 6⟩ (210/100) (230/100) j10_3.Xb j10_4 = true := by decide +kernel
def j10 : Block := ⟨210/100, 230/100, ⟨3, 0, 6⟩, joint, [j10_0, j10_1, j10_2, j10_3, j10_4]⟩
theorem ok_j10 : j10.ok = true :=
  block_ok (by decide +kernel) (rows_cons vj10_0 (rows_cons vj10_1 (rows_cons vj10_2 (rows_cons vj10_3 (rows_cons vj10_4 ((rows_end (by decide +kernel))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_j10

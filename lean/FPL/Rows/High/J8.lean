import FPL.Rows.High.Check
/-! Activities 1.95 to 2, the joint budget (M) of 5.6(b); region W >= 3, V < 6.
Rows found by linear programming (floating point), written as (Xb, 0, v, J, A, Lambda); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def j8_0 : Row := ⟨8.69122, 0, 14.0078, 32.626, 0.0699461, (-0.210217)⟩
def j8_1 : Row := ⟨9.44188, 0, 15.7744, 42.4511, 0.101911, (-0.333967)⟩
def j8_2 : Row := ⟨12.2121, 0, 23.0727, 58.5105, 0.0995485, (-0.19268)⟩
def j8_3 : Row := ⟨18.5941, 0, 57.7676, 259.749, 0.170375, (-0.380023)⟩
def j8_4 : Row := ⟨27.0001, 0, 156.32, 5252.39, 0.218594, (-0.414268)⟩
theorem vj8_0 : rowOK (joint) ⟨3, 0, 6⟩ (195/100) (200/100) 0 j8_0 = true := by decide +kernel
theorem vj8_1 : rowOK (joint) ⟨3, 0, 6⟩ (195/100) (200/100) j8_0.Xb j8_1 = true := by decide +kernel
theorem vj8_2 : rowOK (joint) ⟨3, 0, 6⟩ (195/100) (200/100) j8_1.Xb j8_2 = true := by decide +kernel
theorem vj8_3 : rowOK (joint) ⟨3, 0, 6⟩ (195/100) (200/100) j8_2.Xb j8_3 = true := by decide +kernel
theorem vj8_4 : rowOK (joint) ⟨3, 0, 6⟩ (195/100) (200/100) j8_3.Xb j8_4 = true := by decide +kernel
def j8 : Block := ⟨195/100, 200/100, ⟨3, 0, 6⟩, joint, [j8_0, j8_1, j8_2, j8_3, j8_4]⟩
theorem ok_j8 : j8.ok = true :=
  block_ok (by decide +kernel) (rows_cons vj8_0 (rows_cons vj8_1 (rows_cons vj8_2 (rows_cons vj8_3 (rows_cons vj8_4 ((rows_end (by decide +kernel))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_j8

import FPL.Rows.High.Check
/-! Activities 1.41 to 1.51, the joint budget (M) of 5.6(b); region W >= 3, V < 6.
Rows found by linear programming (floating point), written as (Xb, 0, v, J, A, Lambda); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def j2_0 : Row := ⟨5.57737, 0, 8.20984, 11.869, 0.234921, (-0.207281)⟩
def j2_1 : Row := ⟨7.19976, 0, 11.4102, 15.7044, 0.214154, (-0.290536)⟩
def j2_2 : Row := ⟨10.4049, 0, 20.3816, 25.5005, 0.135111, (-0.244482)⟩
def j2_3 : Row := ⟨16.2304, 0, 54.7894, 100.444, 0.152974, (-0.438)⟩
def j2_4 : Row := ⟨25.0336, 0, 161.91, 1432.86, 0.232738, (-0.602046)⟩
theorem vj2_0 : rowOK (joint) ⟨3, 0, 6⟩ (141/100) (151/100) 0 j2_0 = true := by decide +kernel
theorem vj2_1 : rowOK (joint) ⟨3, 0, 6⟩ (141/100) (151/100) j2_0.Xb j2_1 = true := by decide +kernel
theorem vj2_2 : rowOK (joint) ⟨3, 0, 6⟩ (141/100) (151/100) j2_1.Xb j2_2 = true := by decide +kernel
theorem vj2_3 : rowOK (joint) ⟨3, 0, 6⟩ (141/100) (151/100) j2_2.Xb j2_3 = true := by decide +kernel
theorem vj2_4 : rowOK (joint) ⟨3, 0, 6⟩ (141/100) (151/100) j2_3.Xb j2_4 = true := by decide +kernel
def j2 : Block := ⟨141/100, 151/100, ⟨3, 0, 6⟩, joint, [j2_0, j2_1, j2_2, j2_3, j2_4]⟩
theorem ok_j2 : j2.ok = true :=
  block_ok (by decide +kernel) (rows_cons vj2_0 (rows_cons vj2_1 (rows_cons vj2_2 (rows_cons vj2_3 (rows_cons vj2_4 ((rows_end (by decide +kernel))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_j2

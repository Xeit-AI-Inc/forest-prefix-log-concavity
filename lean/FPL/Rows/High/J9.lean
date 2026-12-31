import FPL.Rows.High.Check
/-! Activities 2 to 2.1, the joint budget (M) of 5.6(b); region W >= 3, V < 6.
Rows found by linear programming (floating point), written as (Xb, 0, v, J, A, Lambda); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def j9_0 : Row := ⟨9.52167, 0, 16.1748, 43.5225, 0.0836245, (-0.293334)⟩
def j9_1 : Row := ⟨9.6103, 0, 17.813, 46.6826, 0.0459436, (-0.22109)⟩
def j9_2 : Row := ⟨9.63964, 0, 20.2477, 51.329, (-0.0122344), (-0.113748)⟩
def j9_3 : Row := ⟨9.68878, 0, 20.2081, 51.307, (-0.00918001), (-0.114855)⟩
def j9_4 : Row := ⟨9.77764, 0, 22.7015, 56.161, (-0.0652599), (-0.00436206)⟩
def j9_5 : Row := ⟨10.0269, 0, 22.5541, 56.1754, (-0.0502336), (-0.00834241)⟩
def j9_6 : Row := ⟨10.5218, 0, 22.217, 56.0515, (-0.0213052), (-0.0177619)⟩
def j9_7 : Row := ⟨11.2453, 0, 22.1433, 59.4561, 0.0192774, (-0.0635976)⟩
def j9_8 : Row := ⟨14.5661, 0, 34.883, 188.142, 0.152557, (-0.457579)⟩
def j9_9 : Row := ⟨22.0612, 0, 85.7068, 721.559, 0.185512, (-0.470789)⟩
def j9_10 : Row := ⟨27.4572, 0, 186.251, 20850.8, 0.144368, (-0.438814)⟩
theorem vj9_0 : rowOK (joint) ⟨3, 0, 6⟩ (200/100) (210/100) 0 j9_0 = true := by decide +kernel
theorem vj9_1 : rowOK (joint) ⟨3, 0, 6⟩ (200/100) (210/100) j9_0.Xb j9_1 = true := by decide +kernel
theorem vj9_2 : rowOK (joint) ⟨3, 0, 6⟩ (200/100) (210/100) j9_1.Xb j9_2 = true := by decide +kernel
theorem vj9_3 : rowOK (joint) ⟨3, 0, 6⟩ (200/100) (210/100) j9_2.Xb j9_3 = true := by decide +kernel
theorem vj9_4 : rowOK (joint) ⟨3, 0, 6⟩ (200/100) (210/100) j9_3.Xb j9_4 = true := by decide +kernel
theorem vj9_5 : rowOK (joint) ⟨3, 0, 6⟩ (200/100) (210/100) j9_4.Xb j9_5 = true := by decide +kernel
theorem vj9_6 : rowOK (joint) ⟨3, 0, 6⟩ (200/100) (210/100) j9_5.Xb j9_6 = true := by decide +kernel
theorem vj9_7 : rowOK (joint) ⟨3, 0, 6⟩ (200/100) (210/100) j9_6.Xb j9_7 = true := by decide +kernel
theorem vj9_8 : rowOK (joint) ⟨3, 0, 6⟩ (200/100) (210/100) j9_7.Xb j9_8 = true := by decide +kernel
theorem vj9_9 : rowOK (joint) ⟨3, 0, 6⟩ (200/100) (210/100) j9_8.Xb j9_9 = true := by decide +kernel
theorem vj9_10 : rowOK (joint) ⟨3, 0, 6⟩ (200/100) (210/100) j9_9.Xb j9_10 = true := by decide +kernel
def j9 : Block := ⟨200/100, 210/100, ⟨3, 0, 6⟩, joint, [j9_0, j9_1, j9_2, j9_3, j9_4, j9_5, j9_6, j9_7, j9_8, j9_9, j9_10]⟩
theorem ok_j9 : j9.ok = true :=
  block_ok (by decide +kernel) (rows_cons vj9_0 (rows_cons vj9_1 (rows_cons vj9_2 (rows_cons vj9_3 (rows_cons vj9_4 (rows_cons vj9_5 (rows_cons vj9_6 (rows_cons vj9_7 (rows_cons vj9_8 (rows_cons vj9_9 (rows_cons vj9_10 ((rows_end (by decide +kernel))))))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_j9

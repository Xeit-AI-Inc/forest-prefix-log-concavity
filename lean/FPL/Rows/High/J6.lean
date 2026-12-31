import FPL.Rows.High.Check
/-! Activities 1.8 to 1.9, the joint budget (M) of 5.6(b); region W >= 3, V < 6.
Rows found by linear programming (floating point), written as (Xb, 0, v, J, A, Lambda); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def j6_0 : Row := ⟨6.99444, 0, 11.4615, 14.7667, (-0.00713985), 0.0333862⟩
def j6_1 : Row := ⟨7.5703, 0, 11.1052, 14.3823, 0.0275736, 0.0409415⟩
def j6_2 : Row := ⟨8.01703, 0, 11.7089, 18.9144, 0.0576639, (-0.0605159)⟩
def j6_3 : Row := ⟨8.95692, 0, 14.1276, 31.4238, 0.111065, (-0.270855)⟩
def j6_4 : Row := ⟨12.3503, 0, 24.1551, 59.4794, 0.138482, (-0.307781)⟩
def j6_5 : Row := ⟨19.1492, 0, 65.2578, 252.239, 0.172179, (-0.491295)⟩
def j6_6 : Row := ⟨26.558, 0, 170.142, 7187.71, 0.217583, (-0.649637)⟩
theorem vj6_0 : rowOK (joint) ⟨3, 0, 6⟩ (180/100) (190/100) 0 j6_0 = true := by decide +kernel
theorem vj6_1 : rowOK (joint) ⟨3, 0, 6⟩ (180/100) (190/100) j6_0.Xb j6_1 = true := by decide +kernel
theorem vj6_2 : rowOK (joint) ⟨3, 0, 6⟩ (180/100) (190/100) j6_1.Xb j6_2 = true := by decide +kernel
theorem vj6_3 : rowOK (joint) ⟨3, 0, 6⟩ (180/100) (190/100) j6_2.Xb j6_3 = true := by decide +kernel
theorem vj6_4 : rowOK (joint) ⟨3, 0, 6⟩ (180/100) (190/100) j6_3.Xb j6_4 = true := by decide +kernel
theorem vj6_5 : rowOK (joint) ⟨3, 0, 6⟩ (180/100) (190/100) j6_4.Xb j6_5 = true := by decide +kernel
theorem vj6_6 : rowOK (joint) ⟨3, 0, 6⟩ (180/100) (190/100) j6_5.Xb j6_6 = true := by decide +kernel
def j6 : Block := ⟨180/100, 190/100, ⟨3, 0, 6⟩, joint, [j6_0, j6_1, j6_2, j6_3, j6_4, j6_5, j6_6]⟩
theorem ok_j6 : j6.ok = true :=
  block_ok (by decide +kernel) (rows_cons vj6_0 (rows_cons vj6_1 (rows_cons vj6_2 (rows_cons vj6_3 (rows_cons vj6_4 (rows_cons vj6_5 (rows_cons vj6_6 ((rows_end (by decide +kernel))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_j6

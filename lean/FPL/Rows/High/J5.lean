import FPL.Rows.High.Check
/-! Activities 1.7 to 1.8, the joint budget (M) of 5.6(b); region W >= 3, V < 6.
Rows found by linear programming (floating point), written as (Xb, 0, v, J, A, Lambda); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def j5_0 : Row := ⟨6.2096, 0, 7.93381, 11.7058, 0.137365, (-0.250383)⟩
def j5_1 : Row := ⟨6.31754, 0, 10.0876, 13.7706, 0.0549853, (-0.0541406)⟩
def j5_2 : Row := ⟨6.42736, 0, 10.049, 13.7131, 0.0588735, (-0.051017)⟩
def j5_3 : Row := ⟨6.53908, 0, 10.448, 14.0354, 0.0404783, (-0.0227933)⟩
def j5_4 : Row := ⟨8.21472, 0, 11.3245, 14.7946, 0.0938818, (-0.0731974)⟩
def j5_5 : Row := ⟨11.1289, 0, 21.6002, 49.5878, 0.168222, (-0.436287)⟩
def j5_6 : Row := ⟨17.2913, 0, 54.1667, 168.063, 0.175609, (-0.509213)⟩
def j5_7 : Row := ⟨26.1334, 0, 150.819, 1474.4, 0.209746, (-0.49098)⟩
theorem vj5_0 : rowOK (joint) ⟨3, 0, 6⟩ (170/100) (180/100) 0 j5_0 = true := by decide +kernel
theorem vj5_1 : rowOK (joint) ⟨3, 0, 6⟩ (170/100) (180/100) j5_0.Xb j5_1 = true := by decide +kernel
theorem vj5_2 : rowOK (joint) ⟨3, 0, 6⟩ (170/100) (180/100) j5_1.Xb j5_2 = true := by decide +kernel
theorem vj5_3 : rowOK (joint) ⟨3, 0, 6⟩ (170/100) (180/100) j5_2.Xb j5_3 = true := by decide +kernel
theorem vj5_4 : rowOK (joint) ⟨3, 0, 6⟩ (170/100) (180/100) j5_3.Xb j5_4 = true := by decide +kernel
theorem vj5_5 : rowOK (joint) ⟨3, 0, 6⟩ (170/100) (180/100) j5_4.Xb j5_5 = true := by decide +kernel
theorem vj5_6 : rowOK (joint) ⟨3, 0, 6⟩ (170/100) (180/100) j5_5.Xb j5_6 = true := by decide +kernel
theorem vj5_7 : rowOK (joint) ⟨3, 0, 6⟩ (170/100) (180/100) j5_6.Xb j5_7 = true := by decide +kernel
def j5 : Block := ⟨170/100, 180/100, ⟨3, 0, 6⟩, joint, [j5_0, j5_1, j5_2, j5_3, j5_4, j5_5, j5_6, j5_7]⟩
theorem ok_j5 : j5.ok = true :=
  block_ok (by decide +kernel) (rows_cons vj5_0 (rows_cons vj5_1 (rows_cons vj5_2 (rows_cons vj5_3 (rows_cons vj5_4 (rows_cons vj5_5 (rows_cons vj5_6 (rows_cons vj5_7 ((rows_end (by decide +kernel)))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_j5

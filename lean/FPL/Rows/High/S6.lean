import FPL.Rows.High.Check
/-! Activities 114/100 to 121/100, two separate budgets theta <= 111/200, omega <= 8/5 (5.6(a)); region W >= 3, 0 <= V < 40.
Rows (Xb, b, v, J, A, Lambda) found by linear programming (floating point); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def s6_0 : Row := ⟨6.92176, 0.0000000000000000082999, 11.3107, 15.1301, 0.201444, (-0.0597769)⟩
def s6_1 : Row := ⟨8.83904, 0.00000000000000000959171, 17.4558, 26.7664, 0.157471, 0.00997632⟩
def s6_2 : Row := ⟨9.23932, 0.00508678, 20.619, 32.8632, 0.130617, 0.0298141⟩
def s6_3 : Row := ⟨9.55377, 0.0155392, 26.7405, 54.3453, 0.1216, (-0.055824)⟩
def s6_4 : Row := ⟨12.1343, 0.036494, 43.5058, 70.5548, 0.106087, (-0.0407627)⟩
def s6_5 : Row := ⟨16.6247, 0.0378645, 89.1439, 166.301, 0.0790084, 0.108954⟩
def s6_6 : Row := ⟨24.7027, 0.0388976, 212.516, 1287.59, 0.17813, (-0.072622)⟩
def s6_7 : Row := ⟨39.3811, 0.0279053, 601.248, 75123, 0.283345, (-0.0927209)⟩
def s6_8 : Row := ⟨65.9145, 0.0195064, 2003.72, 17663031, 0.357178, (-0.0999537)⟩
def s6_9 : Row := ⟨113.827, 0.0118887, 7347.56, 3144710974902, 0.418378, (-0.0958509)⟩
def s6_10 : Row := ⟨161.459, 0.00757828, 22081.6, 4558140598276010803200, 0.213181, (-0.0944811)⟩
theorem ws6_0_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_0 0 (.n (.n .l .l) (.n .l .l)) 571993308 579939552 = true := by decide +kernel
theorem ws6_0_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_0 0 (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 579939552 587885796 = true := by decide +kernel
theorem vs6_0 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (114/100) (121/100) 0 s6_0 = true :=
  rowOK_of_tree (Q1 := 571993308) (Q2 := 587885796) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 579939552) (by decide +kernel) ws6_0_1 ws6_0_2)
theorem ws6_1_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_1 s6_0.Xb (.n (.n .l .l) (.n .l .l)) 571993308 579939552 = true := by decide +kernel
theorem ws6_1_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_1 s6_0.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 579939552 587885796 = true := by decide +kernel
theorem vs6_1 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (114/100) (121/100) s6_0.Xb s6_1 = true :=
  rowOK_of_tree (Q1 := 571993308) (Q2 := 587885796) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 579939552) (by decide +kernel) ws6_1_1 ws6_1_2)
theorem ws6_2_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_2 s6_1.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 571993308 579939552 = true := by decide +kernel
theorem ws6_2_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_2 s6_1.Xb (.n (.n .l .l) (.n .l .l)) 579939552 583912674 = true := by decide +kernel
theorem ws6_2_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_2 s6_1.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 583912674 587885796 = true := by decide +kernel
theorem vs6_2 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (114/100) (121/100) s6_1.Xb s6_2 = true :=
  rowOK_of_tree (Q1 := 571993308) (Q2 := 587885796) (.n (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 579939552) (by decide +kernel) ws6_2_1 (partsT_node (m := 583912674) (by decide +kernel) ws6_2_2 ws6_2_3))
theorem ws6_3_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_3 s6_2.Xb (.n (.n (.n .l .l) .l) (.n (.n .l .l) (.n .l (.n .l .l)))) 571993308 587885796 = true := by decide +kernel
theorem vs6_3 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (114/100) (121/100) s6_2.Xb s6_3 = true :=
  rowOK_of_tree (Q1 := 571993308) (Q2 := 587885796) (.n (.n (.n .l .l) .l) (.n (.n .l .l) (.n .l (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ws6_3_1
theorem ws6_4_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_4 s6_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 571993308 575966430 = true := by decide +kernel
theorem ws6_4_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_4 s6_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 575966430 579939552 = true := by decide +kernel
theorem ws6_4_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_4 s6_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l (.n .l .l))) 579939552 587885796 = true := by decide +kernel
theorem vs6_4 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (114/100) (121/100) s6_3.Xb s6_4 = true :=
  rowOK_of_tree (Q1 := 571993308) (Q2 := 587885796) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n .l (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 579939552) (by decide +kernel) (partsT_node (m := 575966430) (by decide +kernel) ws6_4_1 ws6_4_2) ws6_4_3)
theorem ws6_5_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_5 s6_4.Xb (.n (.n .l .l) (.n .l .l)) 571993308 575966430 = true := by decide +kernel
theorem ws6_5_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_5 s6_4.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 575966430 579939552 = true := by decide +kernel
theorem ws6_5_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_5 s6_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 579939552 581926113 = true := by decide +kernel
theorem ws6_5_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_5 s6_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 581926113 583912674 = true := by decide +kernel
theorem ws6_5_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_5 s6_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 583912674 585899235 = true := by decide +kernel
theorem ws6_5_6 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_5 s6_4.Xb (.n (.n .l .l) (.n .l .l)) 585899235 587885796 = true := by decide +kernel
theorem vs6_5 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (114/100) (121/100) s6_4.Xb s6_5 = true :=
  rowOK_of_tree (Q1 := 571993308) (Q2 := 587885796) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 579939552) (by decide +kernel) (partsT_node (m := 575966430) (by decide +kernel) ws6_5_1 ws6_5_2) (partsT_node (m := 583912674) (by decide +kernel) (partsT_node (m := 581926113) (by decide +kernel) ws6_5_3 ws6_5_4) (partsT_node (m := 585899235) (by decide +kernel) ws6_5_5 ws6_5_6)))
theorem ws6_6_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_6 s6_5.Xb (.n (.n .l .l) (.n .l .l)) 571993308 579939552 = true := by decide +kernel
theorem ws6_6_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_6 s6_5.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 579939552 587885796 = true := by decide +kernel
theorem vs6_6 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (114/100) (121/100) s6_5.Xb s6_6 = true :=
  rowOK_of_tree (Q1 := 571993308) (Q2 := 587885796) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 579939552) (by decide +kernel) ws6_6_1 ws6_6_2)
theorem ws6_7_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_7 s6_6.Xb (.n (.n .l .l) (.n .l .l)) 571993308 579939552 = true := by decide +kernel
theorem ws6_7_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_7 s6_6.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 579939552 587885796 = true := by decide +kernel
theorem vs6_7 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (114/100) (121/100) s6_6.Xb s6_7 = true :=
  rowOK_of_tree (Q1 := 571993308) (Q2 := 587885796) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 579939552) (by decide +kernel) ws6_7_1 ws6_7_2)
theorem ws6_8_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_8 s6_7.Xb (.n (.n .l .l) (.n .l .l)) 571993308 579939552 = true := by decide +kernel
theorem ws6_8_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_8 s6_7.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 579939552 587885796 = true := by decide +kernel
theorem vs6_8 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (114/100) (121/100) s6_7.Xb s6_8 = true :=
  rowOK_of_tree (Q1 := 571993308) (Q2 := 587885796) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 579939552) (by decide +kernel) ws6_8_1 ws6_8_2)
theorem ws6_9_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_9 s6_8.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 571993308 579939552 = true := by decide +kernel
theorem ws6_9_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_9 s6_8.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 579939552 587885796 = true := by decide +kernel
theorem vs6_9 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (114/100) (121/100) s6_8.Xb s6_9 = true :=
  rowOK_of_tree (Q1 := 571993308) (Q2 := 587885796) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 579939552) (by decide +kernel) ws6_9_1 ws6_9_2)
theorem ws6_10_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s6_10 s6_9.Xb (.n .l .l) 571993308 587885796 = true := by decide +kernel
theorem vs6_10 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (114/100) (121/100) s6_9.Xb s6_10 = true :=
  rowOK_of_tree (Q1 := 571993308) (Q2 := 587885796) (.n .l .l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ws6_10_1
def s6 : Block := ⟨114/100, 121/100, ⟨3, 0, 40⟩, sep (111/200) (8/5), [s6_0, s6_1, s6_2, s6_3, s6_4, s6_5, s6_6, s6_7, s6_8, s6_9, s6_10]⟩
theorem ok_s6 : s6.ok = true :=
  block_ok (by decide +kernel) (rows_cons vs6_0 (rows_cons vs6_1 (rows_cons vs6_2 (rows_cons vs6_3 (rows_cons vs6_4 (rows_cons vs6_5 (rows_cons vs6_6 (rows_cons vs6_7 (rows_cons vs6_8 (rows_cons vs6_9 (rows_cons vs6_10 ((rows_end (by decide +kernel))))))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_s6

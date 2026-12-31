import FPL.Rows.High.Check
/-! Activities 71/100 to 96/100, two separate budgets theta <= 111/200, omega <= 8/5 (5.6(a)); region W >= 3, 0 <= V < 40.
Rows (Xb, b, v, J, A, Lambda) found by linear programming (floating point); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def s4_0 : Row := ⟨8.95462, 0, 18.59, 21.3922, 0.19182, 0.033688⟩
def s4_1 : Row := ⟨11.2509, 0.0129471, 30.9111, 39.3861, 0.163731, 0.0417497⟩
def s4_2 : Row := ⟨14.9219, 0.0332268, 67.3279, 64.1614, 0.0716717, 0.00654576⟩
def s4_3 : Row := ⟨21.3484, 0.0318463, 143.412, 271.149, 0.129411, 0.0113524⟩
def s4_4 : Row := ⟨33.3049, 0.0300382, 403.578, 2176.91, 0.218021, 0.050519⟩
def s4_5 : Row := ⟨55.1444, 0.0198452, 1280.85, 291370, 0.287424, 0.110922⟩
def s4_6 : Row := ⟨95.3597, 0.012696, 4690.15, 1034899680, 0.35981, 0.101378⟩
def s4_7 : Row := ⟨164.739, 0.00736219, 17378.1, 13888353851502964, 0.386194, 0.241801⟩
theorem ws4_0_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 445822628 465845561 = true := by decide +kernel
theorem ws4_0_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_0 0 (.n (.n .l .l) (.n .l .l)) 465845561 485868495 = true := by decide +kernel
theorem ws4_0_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_0 0 (.n (.n .l .l) (.n .l .l)) 485868495 505891429 = true := by decide +kernel
theorem ws4_0_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_0 0 (.n (.n .l .l) (.n .l (.n .l .l))) 505891429 525914363 = true := by decide +kernel
theorem vs4_0 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (71/100) (96/100) 0 s4_0 = true :=
  rowOK_of_tree (Q1 := 445822628) (Q2 := 525914363) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 485868495) (by decide +kernel) (partsT_node (m := 465845561) (by decide +kernel) ws4_0_1 ws4_0_2) (partsT_node (m := 505891429) (by decide +kernel) ws4_0_3 ws4_0_4))
theorem ws4_1_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_1 s4_0.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 445822628 465845561 = true := by decide +kernel
theorem ws4_1_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_1 s4_0.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 465845561 485868495 = true := by decide +kernel
theorem ws4_1_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_1 s4_0.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 485868495 505891429 = true := by decide +kernel
theorem ws4_1_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_1 s4_0.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 505891429 515902896 = true := by decide +kernel
theorem ws4_1_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_1 s4_0.Xb (.n (.n .l .l) (.n .l .l)) 515902896 520908629 = true := by decide +kernel
theorem ws4_1_6 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_1 s4_0.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 520908629 525914363 = true := by decide +kernel
theorem vs4_1 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (71/100) (96/100) s4_0.Xb s4_1 = true :=
  rowOK_of_tree (Q1 := 445822628) (Q2 := 525914363) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 485868495) (by decide +kernel) (partsT_node (m := 465845561) (by decide +kernel) ws4_1_1 ws4_1_2) (partsT_node (m := 505891429) (by decide +kernel) ws4_1_3 (partsT_node (m := 515902896) (by decide +kernel) ws4_1_4 (partsT_node (m := 520908629) (by decide +kernel) ws4_1_5 ws4_1_6))))
theorem ws4_2_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_2 s4_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 445822628 465845561 = true := by decide +kernel
theorem ws4_2_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_2 s4_1.Xb (.n (.n .l .l) (.n .l .l)) 465845561 485868495 = true := by decide +kernel
theorem ws4_2_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_2 s4_1.Xb (.n (.n .l .l) (.n .l .l)) 485868495 505891429 = true := by decide +kernel
theorem ws4_2_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_2 s4_1.Xb (.n (.n .l .l) (.n .l (.n .l (.n .l (.n .l .l))))) 505891429 525914363 = true := by decide +kernel
theorem vs4_2 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (71/100) (96/100) s4_1.Xb s4_2 = true :=
  rowOK_of_tree (Q1 := 445822628) (Q2 := 525914363) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 485868495) (by decide +kernel) (partsT_node (m := 465845561) (by decide +kernel) ws4_2_1 ws4_2_2) (partsT_node (m := 505891429) (by decide +kernel) ws4_2_3 ws4_2_4))
theorem ws4_3_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_3 s4_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 445822628 465845561 = true := by decide +kernel
theorem ws4_3_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_3 s4_2.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 465845561 485868495 = true := by decide +kernel
theorem ws4_3_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_3 s4_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 485868495 505891429 = true := by decide +kernel
theorem ws4_3_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_3 s4_2.Xb (.n (.n .l .l) (.n .l .l)) 505891429 515902896 = true := by decide +kernel
theorem ws4_3_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_3 s4_2.Xb (.n .l (.n .l .l)) 515902896 520908629 = true := by decide +kernel
theorem ws4_3_6 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_3 s4_2.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 520908629 525914363 = true := by decide +kernel
theorem vs4_3 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (71/100) (96/100) s4_2.Xb s4_3 = true :=
  rowOK_of_tree (Q1 := 445822628) (Q2 := 525914363) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 485868495) (by decide +kernel) (partsT_node (m := 465845561) (by decide +kernel) ws4_3_1 ws4_3_2) (partsT_node (m := 505891429) (by decide +kernel) ws4_3_3 (partsT_node (m := 515902896) (by decide +kernel) ws4_3_4 (partsT_node (m := 520908629) (by decide +kernel) ws4_3_5 ws4_3_6))))
theorem ws4_4_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_4 s4_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 445822628 465845561 = true := by decide +kernel
theorem ws4_4_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_4 s4_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 465845561 485868495 = true := by decide +kernel
theorem ws4_4_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_4 s4_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 485868495 505891429 = true := by decide +kernel
theorem ws4_4_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_4 s4_3.Xb (.n (.n .l .l) (.n .l .l)) 505891429 515902896 = true := by decide +kernel
theorem ws4_4_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_4 s4_3.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 515902896 520908629 = true := by decide +kernel
theorem ws4_4_6 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_4 s4_3.Xb (.n (.n .l .l) (.n .l .l)) 520908629 523411496 = true := by decide +kernel
theorem ws4_4_7 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_4 s4_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 523411496 525914363 = true := by decide +kernel
theorem vs4_4 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (71/100) (96/100) s4_3.Xb s4_4 = true :=
  rowOK_of_tree (Q1 := 445822628) (Q2 := 525914363) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 485868495) (by decide +kernel) (partsT_node (m := 465845561) (by decide +kernel) ws4_4_1 ws4_4_2) (partsT_node (m := 505891429) (by decide +kernel) ws4_4_3 (partsT_node (m := 515902896) (by decide +kernel) ws4_4_4 (partsT_node (m := 520908629) (by decide +kernel) ws4_4_5 (partsT_node (m := 523411496) (by decide +kernel) ws4_4_6 ws4_4_7)))))
theorem ws4_5_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_5 s4_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 445822628 465845561 = true := by decide +kernel
theorem ws4_5_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_5 s4_4.Xb (.n (.n .l .l) (.n .l .l)) 465845561 485868495 = true := by decide +kernel
theorem ws4_5_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_5 s4_4.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 485868495 505891429 = true := by decide +kernel
theorem ws4_5_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_5 s4_4.Xb (.n (.n .l .l) (.n .l .l)) 505891429 515902896 = true := by decide +kernel
theorem ws4_5_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_5 s4_4.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 515902896 525914363 = true := by decide +kernel
theorem vs4_5 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (71/100) (96/100) s4_4.Xb s4_5 = true :=
  rowOK_of_tree (Q1 := 445822628) (Q2 := 525914363) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 485868495) (by decide +kernel) (partsT_node (m := 465845561) (by decide +kernel) ws4_5_1 ws4_5_2) (partsT_node (m := 505891429) (by decide +kernel) ws4_5_3 (partsT_node (m := 515902896) (by decide +kernel) ws4_5_4 ws4_5_5)))
theorem ws4_6_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_6 s4_5.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 445822628 455834094 = true := by decide +kernel
theorem ws4_6_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_6 s4_5.Xb (.n (.n .l .l) (.n .l .l)) 455834094 465845561 = true := by decide +kernel
theorem ws4_6_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_6 s4_5.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 465845561 485868495 = true := by decide +kernel
theorem ws4_6_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_6 s4_5.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 485868495 505891429 = true := by decide +kernel
theorem ws4_6_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_6 s4_5.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 505891429 515902896 = true := by decide +kernel
theorem ws4_6_6 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_6 s4_5.Xb (.n (.n .l .l) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))) 515902896 520908629 = true := by decide +kernel
theorem ws4_6_7 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_6 s4_5.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 520908629 523411496 = true := by decide +kernel
theorem ws4_6_8 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_6 s4_5.Xb (.n (.n .l .l) (.n .l .l)) 523411496 525914363 = true := by decide +kernel
theorem vs4_6 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (71/100) (96/100) s4_5.Xb s4_6 = true :=
  rowOK_of_tree (Q1 := 445822628) (Q2 := 525914363) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 485868495) (by decide +kernel) (partsT_node (m := 465845561) (by decide +kernel) (partsT_node (m := 455834094) (by decide +kernel) ws4_6_1 ws4_6_2) ws4_6_3) (partsT_node (m := 505891429) (by decide +kernel) ws4_6_4 (partsT_node (m := 515902896) (by decide +kernel) ws4_6_5 (partsT_node (m := 520908629) (by decide +kernel) ws4_6_6 (partsT_node (m := 523411496) (by decide +kernel) ws4_6_7 ws4_6_8)))))
theorem ws4_7_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_7 s4_6.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 445822628 465845561 = true := by decide +kernel
theorem ws4_7_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_7 s4_6.Xb (.n (.n .l .l) (.n .l .l)) 465845561 485868495 = true := by decide +kernel
theorem ws4_7_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_7 s4_6.Xb (.n (.n .l .l) (.n .l .l)) 485868495 505891429 = true := by decide +kernel
theorem ws4_7_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s4_7 s4_6.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 505891429 525914363 = true := by decide +kernel
theorem vs4_7 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (71/100) (96/100) s4_6.Xb s4_7 = true :=
  rowOK_of_tree (Q1 := 445822628) (Q2 := 525914363) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 485868495) (by decide +kernel) (partsT_node (m := 465845561) (by decide +kernel) ws4_7_1 ws4_7_2) (partsT_node (m := 505891429) (by decide +kernel) ws4_7_3 ws4_7_4))
def s4 : Block := ⟨71/100, 96/100, ⟨3, 0, 40⟩, sep (111/200) (8/5), [s4_0, s4_1, s4_2, s4_3, s4_4, s4_5, s4_6, s4_7]⟩
theorem ok_s4 : s4.ok = true :=
  block_ok (by decide +kernel) (rows_cons vs4_0 (rows_cons vs4_1 (rows_cons vs4_2 (rows_cons vs4_3 (rows_cons vs4_4 (rows_cons vs4_5 (rows_cons vs4_6 (rows_cons vs4_7 ((rows_end (by decide +kernel)))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_s4

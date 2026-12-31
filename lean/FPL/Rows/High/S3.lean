import FPL.Rows.High.Check
/-! Activities 50/100 to 71/100, two separate budgets theta <= 111/200, omega <= 8/5 (5.6(a)); region W >= 3, 0 <= V < 40.
Rows (Xb, b, v, J, A, Lambda) found by linear programming (floating point); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def s3_0 : Row := ⟨11.7707, 0, 26.8279, 31.0325, 0.206243, 0.146942⟩
def s3_1 : Row := ⟨15.8669, 0.00748428, 56.706, 69.0831, 0.12073, 0.0600746⟩
def s3_2 : Row := ⟨22.7004, 0.0299445, 153.996, 203.208, 0.123663, 0.314116⟩
def s3_3 : Row := ⟨35.0328, 0.0224521, 402.971, 1911.26, 0.159375, 0.277297⟩
def s3_4 : Row := ⟨58.0054, 0.0166878, 1299.13, 62409.8, 0.225845, 0.233206⟩
def s3_5 : Row := ⟨100.441, 0.0104541, 4750.77, 125132428, 0.292612, 0.200467⟩
def s3_6 : Row := ⟨180.001, 0.00508265, 17211.5, 312629074919875, 0.307213, 0.0926031⟩
theorem ws3_0_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 357913941 363408234 = true := by decide +kernel
theorem ws3_0_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_0 0 (.n (.n .l .l) (.n .l .l)) 363408234 368902527 = true := by decide +kernel
theorem ws3_0_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 368902527 379891113 = true := by decide +kernel
theorem ws3_0_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 379891113 401868285 = true := by decide +kernel
theorem ws3_0_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 401868285 423845457 = true := by decide +kernel
theorem ws3_0_6 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_0 0 (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) 423845457 434834043 = true := by decide +kernel
theorem ws3_0_7 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_0 0 (.n (.n .l .l) (.n .l .l)) 434834043 437581189 = true := by decide +kernel
theorem ws3_0_8 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_0 0 (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 437581189 440328336 = true := by decide +kernel
theorem ws3_0_9 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 440328336 443075482 = true := by decide +kernel
theorem ws3_0_10 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 443075482 445822629 = true := by decide +kernel
theorem vs3_0 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (50/100) (71/100) 0 s3_0 = true :=
  rowOK_of_tree (Q1 := 357913941) (Q2 := 445822629) (.n (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 401868285) (by decide +kernel) (partsT_node (m := 379891113) (by decide +kernel) (partsT_node (m := 368902527) (by decide +kernel) (partsT_node (m := 363408234) (by decide +kernel) ws3_0_1 ws3_0_2) ws3_0_3) ws3_0_4) (partsT_node (m := 423845457) (by decide +kernel) ws3_0_5 (partsT_node (m := 434834043) (by decide +kernel) ws3_0_6 (partsT_node (m := 440328336) (by decide +kernel) (partsT_node (m := 437581189) (by decide +kernel) ws3_0_7 ws3_0_8) (partsT_node (m := 443075482) (by decide +kernel) ws3_0_9 ws3_0_10)))))
theorem ws3_1_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_1 s3_0.Xb (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) 357913941 379891113 = true := by decide +kernel
theorem ws3_1_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_1 s3_0.Xb (.n (.n .l .l) (.n .l .l)) 379891113 401868285 = true := by decide +kernel
theorem ws3_1_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_1 s3_0.Xb (.n (.n .l .l) (.n .l .l)) 401868285 423845457 = true := by decide +kernel
theorem ws3_1_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_1 s3_0.Xb (.n .l (.n .l .l)) 423845457 434834043 = true := by decide +kernel
theorem ws3_1_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_1 s3_0.Xb (.n (.n .l .l) (.n .l .l)) 434834043 440328336 = true := by decide +kernel
theorem ws3_1_6 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_1 s3_0.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) 440328336 445822629 = true := by decide +kernel
theorem vs3_1 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (50/100) (71/100) s3_0.Xb s3_1 = true :=
  rowOK_of_tree (Q1 := 357913941) (Q2 := 445822629) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 401868285) (by decide +kernel) (partsT_node (m := 379891113) (by decide +kernel) ws3_1_1 ws3_1_2) (partsT_node (m := 423845457) (by decide +kernel) ws3_1_3 (partsT_node (m := 434834043) (by decide +kernel) ws3_1_4 (partsT_node (m := 440328336) (by decide +kernel) ws3_1_5 ws3_1_6))))
theorem ws3_2_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_2 s3_1.Xb (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l (.n .l .l))) 357913941 379891113 = true := by decide +kernel
theorem ws3_2_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_2 s3_1.Xb (.n (.n .l .l) (.n .l .l)) 379891113 401868285 = true := by decide +kernel
theorem ws3_2_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_2 s3_1.Xb (.n (.n .l .l) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))) 401868285 423845457 = true := by decide +kernel
theorem ws3_2_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_2 s3_1.Xb (.n (.n .l .l) (.n .l .l)) 423845457 426592603 = true := by decide +kernel
theorem ws3_2_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_2 s3_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 426592603 429339750 = true := by decide +kernel
theorem ws3_2_6 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_2 s3_1.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 429339750 430713323 = true := by decide +kernel
theorem ws3_2_7 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_2 s3_1.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 430713323 432086896 = true := by decide +kernel
theorem ws3_2_8 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_2 s3_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 432086896 434834043 = true := by decide +kernel
theorem ws3_2_9 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_2 s3_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 434834043 440328336 = true := by decide +kernel
theorem ws3_2_10 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_2 s3_1.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 440328336 443075482 = true := by decide +kernel
theorem ws3_2_11 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_2 s3_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 443075482 445822629 = true := by decide +kernel
theorem vs3_2 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (50/100) (71/100) s3_1.Xb s3_2 = true :=
  rowOK_of_tree (Q1 := 357913941) (Q2 := 445822629) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l (.n .l .l))) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 401868285) (by decide +kernel) (partsT_node (m := 379891113) (by decide +kernel) ws3_2_1 ws3_2_2) (partsT_node (m := 423845457) (by decide +kernel) ws3_2_3 (partsT_node (m := 434834043) (by decide +kernel) (partsT_node (m := 429339750) (by decide +kernel) (partsT_node (m := 426592603) (by decide +kernel) ws3_2_4 ws3_2_5) (partsT_node (m := 432086896) (by decide +kernel) (partsT_node (m := 430713323) (by decide +kernel) ws3_2_6 ws3_2_7) ws3_2_8)) (partsT_node (m := 440328336) (by decide +kernel) ws3_2_9 (partsT_node (m := 443075482) (by decide +kernel) ws3_2_10 ws3_2_11)))))
theorem ws3_3_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_3 s3_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 357913941 368902527 = true := by decide +kernel
theorem ws3_3_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_3 s3_2.Xb (.n (.n .l .l) (.n .l .l)) 368902527 379891113 = true := by decide +kernel
theorem ws3_3_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_3 s3_2.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 379891113 401868285 = true := by decide +kernel
theorem ws3_3_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_3 s3_2.Xb (.n (.n .l .l) (.n .l .l)) 401868285 423845457 = true := by decide +kernel
theorem ws3_3_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_3 s3_2.Xb (.n (.n .l .l) (.n .l .l)) 423845457 434834043 = true := by decide +kernel
theorem ws3_3_6 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_3 s3_2.Xb (.n .l .l) 434834043 440328336 = true := by decide +kernel
theorem ws3_3_7 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_3 s3_2.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))) 440328336 445822629 = true := by decide +kernel
theorem vs3_3 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (50/100) (71/100) s3_2.Xb s3_3 = true :=
  rowOK_of_tree (Q1 := 357913941) (Q2 := 445822629) (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 401868285) (by decide +kernel) (partsT_node (m := 379891113) (by decide +kernel) (partsT_node (m := 368902527) (by decide +kernel) ws3_3_1 ws3_3_2) ws3_3_3) (partsT_node (m := 423845457) (by decide +kernel) ws3_3_4 (partsT_node (m := 434834043) (by decide +kernel) ws3_3_5 (partsT_node (m := 440328336) (by decide +kernel) ws3_3_6 ws3_3_7))))
theorem ws3_4_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_4 s3_3.Xb (.n (.n .l .l) (.n .l .l)) 357913941 360661087 = true := by decide +kernel
theorem ws3_4_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_4 s3_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 360661087 363408234 = true := by decide +kernel
theorem ws3_4_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_4 s3_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 363408234 368902527 = true := by decide +kernel
theorem ws3_4_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_4 s3_3.Xb (.n (.n .l .l) (.n (.n .l .l) .l)) 368902527 379891113 = true := by decide +kernel
theorem ws3_4_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_4 s3_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 379891113 401868285 = true := by decide +kernel
theorem ws3_4_6 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_4 s3_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 401868285 423845457 = true := by decide +kernel
theorem ws3_4_7 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_4 s3_3.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 423845457 434834043 = true := by decide +kernel
theorem ws3_4_8 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_4 s3_3.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 434834043 440328336 = true := by decide +kernel
theorem ws3_4_9 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_4 s3_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 440328336 445822629 = true := by decide +kernel
theorem vs3_4 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (50/100) (71/100) s3_3.Xb s3_4 = true :=
  rowOK_of_tree (Q1 := 357913941) (Q2 := 445822629) (.n (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l))) (.n (.n .l .l) (.n (.n .l .l) .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 401868285) (by decide +kernel) (partsT_node (m := 379891113) (by decide +kernel) (partsT_node (m := 368902527) (by decide +kernel) (partsT_node (m := 363408234) (by decide +kernel) (partsT_node (m := 360661087) (by decide +kernel) ws3_4_1 ws3_4_2) ws3_4_3) ws3_4_4) ws3_4_5) (partsT_node (m := 423845457) (by decide +kernel) ws3_4_6 (partsT_node (m := 434834043) (by decide +kernel) ws3_4_7 (partsT_node (m := 440328336) (by decide +kernel) ws3_4_8 ws3_4_9))))
theorem ws3_5_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_5 s3_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 357913941 363408234 = true := by decide +kernel
theorem ws3_5_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_5 s3_4.Xb (.n (.n .l .l) .l) 363408234 368902527 = true := by decide +kernel
theorem ws3_5_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_5 s3_4.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 368902527 379891113 = true := by decide +kernel
theorem ws3_5_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_5 s3_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 379891113 401868285 = true := by decide +kernel
theorem ws3_5_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_5 s3_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 401868285 423845457 = true := by decide +kernel
theorem ws3_5_6 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_5 s3_4.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 423845457 434834043 = true := by decide +kernel
theorem ws3_5_7 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_5 s3_4.Xb (.n (.n .l .l) (.n .l .l)) 434834043 440328336 = true := by decide +kernel
theorem ws3_5_8 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_5 s3_4.Xb (.n .l (.n .l .l)) 440328336 443075482 = true := by decide +kernel
theorem ws3_5_9 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_5 s3_4.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 443075482 444449055 = true := by decide +kernel
theorem ws3_5_10 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_5 s3_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 444449055 445822629 = true := by decide +kernel
theorem vs3_5 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (50/100) (71/100) s3_4.Xb s3_5 = true :=
  rowOK_of_tree (Q1 := 357913941) (Q2 := 445822629) (.n (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) .l)) (.n (.n (.n .l .l) .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 401868285) (by decide +kernel) (partsT_node (m := 379891113) (by decide +kernel) (partsT_node (m := 368902527) (by decide +kernel) (partsT_node (m := 363408234) (by decide +kernel) ws3_5_1 ws3_5_2) ws3_5_3) ws3_5_4) (partsT_node (m := 423845457) (by decide +kernel) ws3_5_5 (partsT_node (m := 434834043) (by decide +kernel) ws3_5_6 (partsT_node (m := 440328336) (by decide +kernel) ws3_5_7 (partsT_node (m := 443075482) (by decide +kernel) ws3_5_8 (partsT_node (m := 444449055) (by decide +kernel) ws3_5_9 ws3_5_10))))))
theorem ws3_6_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_6 s3_5.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 357913941 368902527 = true := by decide +kernel
theorem ws3_6_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_6 s3_5.Xb (.n (.n .l .l) (.n .l .l)) 368902527 379891113 = true := by decide +kernel
theorem ws3_6_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_6 s3_5.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 379891113 401868285 = true := by decide +kernel
theorem ws3_6_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_6 s3_5.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 401868285 423845457 = true := by decide +kernel
theorem ws3_6_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_6 s3_5.Xb (.n (.n .l .l) (.n .l .l)) 423845457 434834043 = true := by decide +kernel
theorem ws3_6_6 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s3_6 s3_5.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 434834043 445822629 = true := by decide +kernel
theorem vs3_6 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (50/100) (71/100) s3_5.Xb s3_6 = true :=
  rowOK_of_tree (Q1 := 357913941) (Q2 := 445822629) (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 401868285) (by decide +kernel) (partsT_node (m := 379891113) (by decide +kernel) (partsT_node (m := 368902527) (by decide +kernel) ws3_6_1 ws3_6_2) ws3_6_3) (partsT_node (m := 423845457) (by decide +kernel) ws3_6_4 (partsT_node (m := 434834043) (by decide +kernel) ws3_6_5 ws3_6_6)))
def s3 : Block := ⟨50/100, 71/100, ⟨3, 0, 40⟩, sep (111/200) (8/5), [s3_0, s3_1, s3_2, s3_3, s3_4, s3_5, s3_6]⟩
theorem ok_s3 : s3.ok = true :=
  block_ok (by decide +kernel) (rows_cons vs3_0 (rows_cons vs3_1 (rows_cons vs3_2 (rows_cons vs3_3 (rows_cons vs3_4 (rows_cons vs3_5 (rows_cons vs3_6 ((rows_end (by decide +kernel))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_s3

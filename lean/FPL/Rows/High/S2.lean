import FPL.Rows.High.Check
/-! Activities 35/100 to 50/100, two separate budgets theta <= 123/200, omega <= 7/8 (5.6(a)); region W >= 3, 0 <= V < 40.
Rows (Xb, b, v, J, A, Lambda) found by linear programming (floating point); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def s2_0 : Row := ⟨10.7704, 0, 33.1966, 40.0418, 0.249823, 0.263186⟩
def s2_1 : Row := ⟨13.171, 0.0132771, 37.7704, 42.8338, 0.254859, 0.378995⟩
def s2_2 : Row := ⟨16.0197, 0.018708, 53.5845, 54.4675, 0.168037, 0.507387⟩
def s2_3 : Row := ⟨21.948, 0.0239826, 109.805, 105.083, 0.164188, 0.375468⟩
def s2_4 : Row := ⟨32.2617, 0.0223565, 268.709, 318.042, 0.155717, 0.294805⟩
def s2_5 : Row := ⟨49.5198, 0.0147133, 733.554, 4847.53, 0.155249, 0.211673⟩
def s2_6 : Row := ⟨78.0947, 0.00960078, 2198.29, 376834, 0.140985, 0.133086⟩
def s2_7 : Row := ⟨126.629, 0.0064983, 7167.68, 374585273, 0.173126, (-0.0280595)⟩
def s2_8 : Row := ⟨208.286, 0.00400602, 21189.4, 298385839807598, 0.242016, 0.102978⟩
theorem ws2_0_1 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_0 0 .l 278377509 298261617 = true := by decide +kernel
theorem ws2_0_2 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 298261617 303232644 = true := by decide +kernel
theorem ws2_0_3 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 303232644 308203671 = true := by decide +kernel
theorem ws2_0_4 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 308203671 318145725 = true := by decide +kernel
theorem ws2_0_5 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 318145725 328087779 = true := by decide +kernel
theorem ws2_0_6 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 328087779 338029833 = true := by decide +kernel
theorem ws2_0_7 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 338029833 347971887 = true := by decide +kernel
theorem ws2_0_8 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_0 0 (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 347971887 357913942 = true := by decide +kernel
theorem vs2_0 : rowOK (sep (123/200) (7/8)) ⟨3, 0, 40⟩ (35/100) (50/100) 0 s2_0 = true :=
  rowOK_of_tree (Q1 := 278377509) (Q2 := 357913942) (.n (.n .l (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 318145725) (by decide +kernel) (partsT_node (m := 298261617) (by decide +kernel) ws2_0_1 (partsT_node (m := 308203671) (by decide +kernel) (partsT_node (m := 303232644) (by decide +kernel) ws2_0_2 ws2_0_3) ws2_0_4)) (partsT_node (m := 338029833) (by decide +kernel) (partsT_node (m := 328087779) (by decide +kernel) ws2_0_5 ws2_0_6) (partsT_node (m := 347971887) (by decide +kernel) ws2_0_7 ws2_0_8)))
theorem ws2_1_1 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_1 s2_0.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 278377509 283348536 = true := by decide +kernel
theorem ws2_1_2 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_1 s2_0.Xb (.n (.n .l .l) (.n .l .l)) 283348536 288319563 = true := by decide +kernel
theorem ws2_1_3 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_1 s2_0.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 288319563 298261617 = true := by decide +kernel
theorem ws2_1_4 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_1 s2_0.Xb (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) .l)) 298261617 318145725 = true := by decide +kernel
theorem ws2_1_5 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_1 s2_0.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 318145725 338029833 = true := by decide +kernel
theorem ws2_1_6 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_1 s2_0.Xb (.n (.n .l .l) (.n .l .l)) 338029833 347971887 = true := by decide +kernel
theorem ws2_1_7 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_1 s2_0.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))) 347971887 357913942 = true := by decide +kernel
theorem vs2_1 : rowOK (sep (123/200) (7/8)) ⟨3, 0, 40⟩ (35/100) (50/100) s2_0.Xb s2_1 = true :=
  rowOK_of_tree (Q1 := 278377509) (Q2 := 357913942) (.n (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) .l))) (.n (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 318145725) (by decide +kernel) (partsT_node (m := 298261617) (by decide +kernel) (partsT_node (m := 288319563) (by decide +kernel) (partsT_node (m := 283348536) (by decide +kernel) ws2_1_1 ws2_1_2) ws2_1_3) ws2_1_4) (partsT_node (m := 338029833) (by decide +kernel) ws2_1_5 (partsT_node (m := 347971887) (by decide +kernel) ws2_1_6 ws2_1_7)))
theorem ws2_2_1 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_2 s2_1.Xb (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) .l)) 278377509 288319563 = true := by decide +kernel
theorem ws2_2_2 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_2 s2_1.Xb (.n (.n .l .l) (.n .l .l)) 288319563 298261617 = true := by decide +kernel
theorem ws2_2_3 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_2 s2_1.Xb (.n (.n .l .l) (.n .l .l)) 298261617 318145725 = true := by decide +kernel
theorem ws2_2_4 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_2 s2_1.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 318145725 338029833 = true := by decide +kernel
theorem ws2_2_5 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_2 s2_1.Xb (.n .l (.n .l .l)) 338029833 343000860 = true := by decide +kernel
theorem ws2_2_6 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_2 s2_1.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 343000860 347971887 = true := by decide +kernel
theorem ws2_2_7 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_2 s2_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 347971887 352942914 = true := by decide +kernel
theorem ws2_2_8 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_2 s2_1.Xb (.n (.n .l .l) (.n .l .l)) 352942914 355428428 = true := by decide +kernel
theorem ws2_2_9 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_2 s2_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 355428428 357913942 = true := by decide +kernel
theorem vs2_2 : rowOK (sep (123/200) (7/8)) ⟨3, 0, 40⟩ (35/100) (50/100) s2_1.Xb s2_2 = true :=
  rowOK_of_tree (Q1 := 278377509) (Q2 := 357913942) (.n (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 318145725) (by decide +kernel) (partsT_node (m := 298261617) (by decide +kernel) (partsT_node (m := 288319563) (by decide +kernel) ws2_2_1 ws2_2_2) ws2_2_3) (partsT_node (m := 338029833) (by decide +kernel) ws2_2_4 (partsT_node (m := 347971887) (by decide +kernel) (partsT_node (m := 343000860) (by decide +kernel) ws2_2_5 ws2_2_6) (partsT_node (m := 352942914) (by decide +kernel) ws2_2_7 (partsT_node (m := 355428428) (by decide +kernel) ws2_2_8 ws2_2_9)))))
theorem ws2_3_1 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_3 s2_2.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 278377509 288319563 = true := by decide +kernel
theorem ws2_3_2 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_3 s2_2.Xb (.n (.n .l .l) (.n .l .l)) 288319563 298261617 = true := by decide +kernel
theorem ws2_3_3 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_3 s2_2.Xb (.n (.n .l .l) (.n .l .l)) 298261617 318145725 = true := by decide +kernel
theorem ws2_3_4 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_3 s2_2.Xb (.n (.n (.n .l .l) .l) (.n .l (.n .l .l))) 318145725 338029833 = true := by decide +kernel
theorem ws2_3_5 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_3 s2_2.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 338029833 343000860 = true := by decide +kernel
theorem ws2_3_6 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_3 s2_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 343000860 347971887 = true := by decide +kernel
theorem ws2_3_7 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_3 s2_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 347971887 352942914 = true := by decide +kernel
theorem ws2_3_8 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_3 s2_2.Xb (.n (.n .l .l) (.n .l .l)) 352942914 357913942 = true := by decide +kernel
theorem vs2_3 : rowOK (sep (123/200) (7/8)) ⟨3, 0, 40⟩ (35/100) (50/100) s2_2.Xb s2_3 = true :=
  rowOK_of_tree (Q1 := 278377509) (Q2 := 357913942) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n (.n .l .l) .l) (.n .l (.n .l .l))) (.n (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 318145725) (by decide +kernel) (partsT_node (m := 298261617) (by decide +kernel) (partsT_node (m := 288319563) (by decide +kernel) ws2_3_1 ws2_3_2) ws2_3_3) (partsT_node (m := 338029833) (by decide +kernel) ws2_3_4 (partsT_node (m := 347971887) (by decide +kernel) (partsT_node (m := 343000860) (by decide +kernel) ws2_3_5 ws2_3_6) (partsT_node (m := 352942914) (by decide +kernel) ws2_3_7 ws2_3_8))))
theorem ws2_4_1 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_4 s2_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 278377509 283348536 = true := by decide +kernel
theorem ws2_4_2 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_4 s2_3.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 283348536 288319563 = true := by decide +kernel
theorem ws2_4_3 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_4 s2_3.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 288319563 298261617 = true := by decide +kernel
theorem ws2_4_4 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_4 s2_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 298261617 318145725 = true := by decide +kernel
theorem ws2_4_5 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_4 s2_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 318145725 338029833 = true := by decide +kernel
theorem ws2_4_6 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_4 s2_3.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 338029833 343000860 = true := by decide +kernel
theorem ws2_4_7 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_4 s2_3.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 343000860 345486373 = true := by decide +kernel
theorem ws2_4_8 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_4 s2_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 345486373 347971887 = true := by decide +kernel
theorem ws2_4_9 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_4 s2_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 347971887 350457400 = true := by decide +kernel
theorem ws2_4_10 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_4 s2_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 350457400 352942914 = true := by decide +kernel
theorem ws2_4_11 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_4 s2_3.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 352942914 357913942 = true := by decide +kernel
theorem vs2_4 : rowOK (sep (123/200) (7/8)) ⟨3, 0, 40⟩ (35/100) (50/100) s2_3.Xb s2_4 = true :=
  rowOK_of_tree (Q1 := 278377509) (Q2 := 357913942) (.n (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) .l) (.n .l .l))) (.n (.n (.n .l .l) .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l))) (.n (.n (.n .l .l) .l) (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 318145725) (by decide +kernel) (partsT_node (m := 298261617) (by decide +kernel) (partsT_node (m := 288319563) (by decide +kernel) (partsT_node (m := 283348536) (by decide +kernel) ws2_4_1 ws2_4_2) ws2_4_3) ws2_4_4) (partsT_node (m := 338029833) (by decide +kernel) ws2_4_5 (partsT_node (m := 347971887) (by decide +kernel) (partsT_node (m := 343000860) (by decide +kernel) ws2_4_6 (partsT_node (m := 345486373) (by decide +kernel) ws2_4_7 ws2_4_8)) (partsT_node (m := 352942914) (by decide +kernel) (partsT_node (m := 350457400) (by decide +kernel) ws2_4_9 ws2_4_10) ws2_4_11))))
theorem ws2_5_1 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_5 s2_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 278377509 283348536 = true := by decide +kernel
theorem ws2_5_2 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_5 s2_4.Xb (.n (.n .l .l) .l) 283348536 288319563 = true := by decide +kernel
theorem ws2_5_3 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_5 s2_4.Xb (.n (.n .l .l) (.n .l .l)) 288319563 298261617 = true := by decide +kernel
theorem ws2_5_4 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_5 s2_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 298261617 318145725 = true := by decide +kernel
theorem ws2_5_5 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_5 s2_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 318145725 338029833 = true := by decide +kernel
theorem ws2_5_6 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_5 s2_4.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 338029833 347971887 = true := by decide +kernel
theorem ws2_5_7 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_5 s2_4.Xb (.n (.n .l .l) (.n .l .l)) 347971887 352942914 = true := by decide +kernel
theorem ws2_5_8 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_5 s2_4.Xb (.n (.n .l .l) (.n .l (.n .l (.n .l (.n .l .l))))) 352942914 357913942 = true := by decide +kernel
theorem vs2_5 : rowOK (sep (123/200) (7/8)) ⟨3, 0, 40⟩ (35/100) (50/100) s2_4.Xb s2_5 = true :=
  rowOK_of_tree (Q1 := 278377509) (Q2 := 357913942) (.n (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l (.n .l (.n .l .l))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 318145725) (by decide +kernel) (partsT_node (m := 298261617) (by decide +kernel) (partsT_node (m := 288319563) (by decide +kernel) (partsT_node (m := 283348536) (by decide +kernel) ws2_5_1 ws2_5_2) ws2_5_3) ws2_5_4) (partsT_node (m := 338029833) (by decide +kernel) ws2_5_5 (partsT_node (m := 347971887) (by decide +kernel) ws2_5_6 (partsT_node (m := 352942914) (by decide +kernel) ws2_5_7 ws2_5_8))))
theorem ws2_6_1 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_6 s2_5.Xb (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) .l)) 278377509 288319563 = true := by decide +kernel
theorem ws2_6_2 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_6 s2_5.Xb (.n (.n .l .l) (.n .l .l)) 288319563 298261617 = true := by decide +kernel
theorem ws2_6_3 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_6 s2_5.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 298261617 318145725 = true := by decide +kernel
theorem ws2_6_4 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_6 s2_5.Xb (.n (.n .l .l) (.n .l .l)) 318145725 338029833 = true := by decide +kernel
theorem ws2_6_5 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_6 s2_5.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) 338029833 357913942 = true := by decide +kernel
theorem vs2_6 : rowOK (sep (123/200) (7/8)) ⟨3, 0, 40⟩ (35/100) (50/100) s2_5.Xb s2_6 = true :=
  rowOK_of_tree (Q1 := 278377509) (Q2 := 357913942) (.n (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 318145725) (by decide +kernel) (partsT_node (m := 298261617) (by decide +kernel) (partsT_node (m := 288319563) (by decide +kernel) ws2_6_1 ws2_6_2) ws2_6_3) (partsT_node (m := 338029833) (by decide +kernel) ws2_6_4 ws2_6_5))
theorem ws2_7_1 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_7 s2_6.Xb (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) 278377509 283348536 = true := by decide +kernel
theorem ws2_7_2 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_7 s2_6.Xb (.n (.n .l .l) (.n .l .l)) 283348536 288319563 = true := by decide +kernel
theorem ws2_7_3 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_7 s2_6.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 288319563 298261617 = true := by decide +kernel
theorem ws2_7_4 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_7 s2_6.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 298261617 318145725 = true := by decide +kernel
theorem ws2_7_5 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_7 s2_6.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 318145725 338029833 = true := by decide +kernel
theorem ws2_7_6 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_7 s2_6.Xb (.n (.n .l .l) (.n .l .l)) 338029833 347971887 = true := by decide +kernel
theorem ws2_7_7 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_7 s2_6.Xb (.n .l (.n .l .l)) 347971887 352942914 = true := by decide +kernel
theorem ws2_7_8 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_7 s2_6.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))) 352942914 357913942 = true := by decide +kernel
theorem vs2_7 : rowOK (sep (123/200) (7/8)) ⟨3, 0, 40⟩ (35/100) (50/100) s2_6.Xb s2_7 = true :=
  rowOK_of_tree (Q1 := 278377509) (Q2 := 357913942) (.n (.n (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 318145725) (by decide +kernel) (partsT_node (m := 298261617) (by decide +kernel) (partsT_node (m := 288319563) (by decide +kernel) (partsT_node (m := 283348536) (by decide +kernel) ws2_7_1 ws2_7_2) ws2_7_3) ws2_7_4) (partsT_node (m := 338029833) (by decide +kernel) ws2_7_5 (partsT_node (m := 347971887) (by decide +kernel) ws2_7_6 (partsT_node (m := 352942914) (by decide +kernel) ws2_7_7 ws2_7_8))))
theorem ws2_8_1 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_8 s2_7.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 278377509 288319563 = true := by decide +kernel
theorem ws2_8_2 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_8 s2_7.Xb (.n (.n .l .l) (.n .l .l)) 288319563 298261617 = true := by decide +kernel
theorem ws2_8_3 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_8 s2_7.Xb (.n (.n .l .l) (.n .l .l)) 298261617 318145725 = true := by decide +kernel
theorem ws2_8_4 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_8 s2_7.Xb (.n (.n .l .l) (.n .l .l)) 318145725 338029833 = true := by decide +kernel
theorem ws2_8_5a : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_8 s2_7.Xb (.n (.n .l .l) (.n .l .l)) 338029833 347971887 = true := by decide +kernel
theorem ws2_8_5b : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_8 s2_7.Xb (.n (.n .l .l) (.n .l .l)) 347971887 357913942 = true := by decide +kernel
theorem ws2_8_5 : partsT (sep (123/200) (7/8)) ⟨3, 0, 40⟩ s2_8 s2_7.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 338029833 357913942 = true := partsT_node (by norm_num) ws2_8_5a ws2_8_5b
theorem vs2_8 : rowOK (sep (123/200) (7/8)) ⟨3, 0, 40⟩ (35/100) (50/100) s2_7.Xb s2_8 = true :=
  rowOK_of_tree (Q1 := 278377509) (Q2 := 357913942) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 318145725) (by decide +kernel) (partsT_node (m := 298261617) (by decide +kernel) (partsT_node (m := 288319563) (by decide +kernel) ws2_8_1 ws2_8_2) ws2_8_3) (partsT_node (m := 338029833) (by decide +kernel) ws2_8_4 ws2_8_5))
def s2 : Block := ⟨35/100, 50/100, ⟨3, 0, 40⟩, sep (123/200) (7/8), [s2_0, s2_1, s2_2, s2_3, s2_4, s2_5, s2_6, s2_7, s2_8]⟩
theorem ok_s2 : s2.ok = true :=
  block_ok (by decide +kernel) (rows_cons vs2_0 (rows_cons vs2_1 (rows_cons vs2_2 (rows_cons vs2_3 (rows_cons vs2_4 (rows_cons vs2_5 (rows_cons vs2_6 (rows_cons vs2_7 (rows_cons vs2_8 ((rows_end (by decide +kernel))))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_s2

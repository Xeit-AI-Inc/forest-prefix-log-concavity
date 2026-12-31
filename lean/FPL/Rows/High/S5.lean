import FPL.Rows.High.Check
/-! Activities 96/100 to 114/100, two separate budgets theta <= 111/200, omega <= 8/5 (5.6(a)); region W >= 3, 0 <= V < 40.
Rows (Xb, b, v, J, A, Lambda) found by linear programming (floating point); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def s5_0 : Row := ⟨7.26974, 0, 12.7364, 16.0007, 0.199347, (-0.0135291)⟩
def s5_1 : Row := ⟨8.8901, 0.0000000000000000102454, 18.7008, 27.4667, 0.17411, (-0.0168034)⟩
def s5_2 : Row := ⟨9.44478, 0.0182531, 27.6481, 28.7959, 0.0384818, 0.0453856⟩
def s5_3 : Row := ⟨11.3026, 0.0380182, 41.2714, 56.0558, 0.0871739, (-0.00175667)⟩
def s5_4 : Row := ⟨15.6538, 0.0494851, 81.4161, 94.9797, 0.118934, 0.0086879⟩
def s5_5 : Row := ⟨23.6408, 0.039833, 199.256, 779.433, 0.194174, 0.0155839⟩
def s5_6 : Row := ⟨37.6881, 0.0287787, 548.306, 10441.6, 0.234568, 0.0246733⟩
def s5_7 : Row := ⟨63.0809, 0.0191645, 1801.1, 4064150, 0.323348, 0.0170849⟩
def s5_8 : Row := ⟨109.548, 0.0117261, 6695.24, 378543304459, 0.391817, 0.0321399⟩
def s5_9 : Row := ⟨160.688, 0.00742991, 20987.8, 127863273711799762944, 0.23064, 0.0148585⟩
theorem ws5_0_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 525914362 548953835 = true := by decide +kernel
theorem ws5_0_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_0 0 (.n (.n .l .l) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))) 548953835 571993309 = true := by decide +kernel
theorem vs5_0 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (96/100) (114/100) 0 s5_0 = true :=
  rowOK_of_tree (Q1 := 525914362) (Q2 := 571993309) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 548953835) (by decide +kernel) ws5_0_1 ws5_0_2)
theorem ws5_1_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_1 s5_0.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 525914362 548953835 = true := by decide +kernel
theorem ws5_1_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_1 s5_0.Xb (.n .l (.n .l .l)) 548953835 560473572 = true := by decide +kernel
theorem ws5_1_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_1 s5_0.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 560473572 571993309 = true := by decide +kernel
theorem vs5_1 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (96/100) (114/100) s5_0.Xb s5_1 = true :=
  rowOK_of_tree (Q1 := 525914362) (Q2 := 571993309) (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 548953835) (by decide +kernel) ws5_1_1 (partsT_node (m := 560473572) (by decide +kernel) ws5_1_2 ws5_1_3))
theorem ws5_2_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_2 s5_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 525914362 548953835 = true := by decide +kernel
theorem ws5_2_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_2 s5_1.Xb (.n (.n .l .l) (.n .l (.n .l (.n .l .l)))) 548953835 571993309 = true := by decide +kernel
theorem vs5_2 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (96/100) (114/100) s5_1.Xb s5_2 = true :=
  rowOK_of_tree (Q1 := 525914362) (Q2 := 571993309) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 548953835) (by decide +kernel) ws5_2_1 ws5_2_2)
theorem ws5_3_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_3 s5_2.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 525914362 548953835 = true := by decide +kernel
theorem ws5_3_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_3 s5_2.Xb (.n .l (.n .l .l)) 548953835 560473572 = true := by decide +kernel
theorem ws5_3_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_3 s5_2.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 560473572 571993309 = true := by decide +kernel
theorem vs5_3 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (96/100) (114/100) s5_2.Xb s5_3 = true :=
  rowOK_of_tree (Q1 := 525914362) (Q2 := 571993309) (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 548953835) (by decide +kernel) ws5_3_1 (partsT_node (m := 560473572) (by decide +kernel) ws5_3_2 ws5_3_3))
theorem ws5_4_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_4 s5_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 525914362 548953835 = true := by decide +kernel
theorem ws5_4_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_4 s5_3.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 548953835 560473572 = true := by decide +kernel
theorem ws5_4_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_4 s5_3.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 560473572 566233440 = true := by decide +kernel
theorem ws5_4_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_4 s5_3.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 566233440 569113374 = true := by decide +kernel
theorem ws5_4_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_4 s5_3.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 569113374 571993309 = true := by decide +kernel
theorem vs5_4 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (96/100) (114/100) s5_3.Xb s5_4 = true :=
  rowOK_of_tree (Q1 := 525914362) (Q2 := 571993309) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) .l) (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 548953835) (by decide +kernel) ws5_4_1 (partsT_node (m := 560473572) (by decide +kernel) ws5_4_2 (partsT_node (m := 566233440) (by decide +kernel) ws5_4_3 (partsT_node (m := 569113374) (by decide +kernel) ws5_4_4 ws5_4_5))))
theorem ws5_5_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_5 s5_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 525914362 548953835 = true := by decide +kernel
theorem ws5_5_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_5 s5_4.Xb (.n (.n .l .l) (.n .l .l)) 548953835 560473572 = true := by decide +kernel
theorem ws5_5_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_5 s5_4.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 560473572 571993309 = true := by decide +kernel
theorem vs5_5 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (96/100) (114/100) s5_4.Xb s5_5 = true :=
  rowOK_of_tree (Q1 := 525914362) (Q2 := 571993309) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 548953835) (by decide +kernel) ws5_5_1 (partsT_node (m := 560473572) (by decide +kernel) ws5_5_2 ws5_5_3))
theorem ws5_6_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_6 s5_5.Xb (.n (.n .l .l) (.n .l .l)) 525914362 537434098 = true := by decide +kernel
theorem ws5_6_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_6 s5_5.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 537434098 548953835 = true := by decide +kernel
theorem ws5_6_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_6 s5_5.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 548953835 560473572 = true := by decide +kernel
theorem ws5_6_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_6 s5_5.Xb (.n (.n (.n .l .l) .l) (.n .l (.n .l (.n .l .l)))) 560473572 571993309 = true := by decide +kernel
theorem vs5_6 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (96/100) (114/100) s5_5.Xb s5_6 = true :=
  rowOK_of_tree (Q1 := 525914362) (Q2 := 571993309) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) .l) (.n .l (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 548953835) (by decide +kernel) (partsT_node (m := 537434098) (by decide +kernel) ws5_6_1 ws5_6_2) (partsT_node (m := 560473572) (by decide +kernel) ws5_6_3 ws5_6_4))
theorem ws5_7_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_7 s5_6.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 525914362 548953835 = true := by decide +kernel
theorem ws5_7_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_7 s5_6.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 548953835 560473572 = true := by decide +kernel
theorem ws5_7_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_7 s5_6.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 560473572 571993309 = true := by decide +kernel
theorem vs5_7 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (96/100) (114/100) s5_6.Xb s5_7 = true :=
  rowOK_of_tree (Q1 := 525914362) (Q2 := 571993309) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 548953835) (by decide +kernel) ws5_7_1 (partsT_node (m := 560473572) (by decide +kernel) ws5_7_2 ws5_7_3))
theorem ws5_8_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_8 s5_7.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 525914362 537434098 = true := by decide +kernel
theorem ws5_8_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_8 s5_7.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 537434098 548953835 = true := by decide +kernel
theorem ws5_8_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_8 s5_7.Xb (.n (.n .l .l) (.n .l .l)) 548953835 554713703 = true := by decide +kernel
theorem ws5_8_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_8 s5_7.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 554713703 560473572 = true := by decide +kernel
theorem ws5_8_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_8 s5_7.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 560473572 566233440 = true := by decide +kernel
theorem ws5_8_6 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_8 s5_7.Xb (.n (.n .l .l) (.n .l .l)) 566233440 569113374 = true := by decide +kernel
theorem ws5_8_7 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_8 s5_7.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 569113374 571993309 = true := by decide +kernel
theorem vs5_8 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (96/100) (114/100) s5_7.Xb s5_8 = true :=
  rowOK_of_tree (Q1 := 525914362) (Q2 := 571993309) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 548953835) (by decide +kernel) (partsT_node (m := 537434098) (by decide +kernel) ws5_8_1 ws5_8_2) (partsT_node (m := 560473572) (by decide +kernel) (partsT_node (m := 554713703) (by decide +kernel) ws5_8_3 ws5_8_4) (partsT_node (m := 566233440) (by decide +kernel) ws5_8_5 (partsT_node (m := 569113374) (by decide +kernel) ws5_8_6 ws5_8_7))))
theorem ws5_9_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s5_9 s5_8.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 525914362 571993309 = true := by decide +kernel
theorem vs5_9 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (96/100) (114/100) s5_8.Xb s5_9 = true :=
  rowOK_of_tree (Q1 := 525914362) (Q2 := 571993309) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ws5_9_1
def s5 : Block := ⟨96/100, 114/100, ⟨3, 0, 40⟩, sep (111/200) (8/5), [s5_0, s5_1, s5_2, s5_3, s5_4, s5_5, s5_6, s5_7, s5_8, s5_9]⟩
theorem ok_s5 : s5.ok = true :=
  block_ok (by decide +kernel) (rows_cons vs5_0 (rows_cons vs5_1 (rows_cons vs5_2 (rows_cons vs5_3 (rows_cons vs5_4 (rows_cons vs5_5 (rows_cons vs5_6 (rows_cons vs5_7 (rows_cons vs5_8 (rows_cons vs5_9 ((rows_end (by decide +kernel)))))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_s5

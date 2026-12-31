import FPL.Rows.High.Check
/-! Activities 230/100 to 251/100, joint, region W >= 3, 0 <= V < 40. S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High
def k2_0 : Row := ⟨22.8921, 0, 93.5283, 2368.55, 0.135747, (-0.468098)⟩
def k2_1 : Row := ⟨30.9096, 0, 190.526, 7456.87, 0.124287, (-0.339707)⟩
def k2_2 : Row := ⟨44.0402, 0, 468.448, 1633770, 0.319452, (-0.802829)⟩
def k2_3 : Row := ⟨65.5065, 0, 1492.72, 145826819, 0.487565, (-1.00945)⟩
def k2_4 : Row := ⟨92.1592, 0, 4243.56, 9117060831, 0.621099, (-1.14918)⟩
def k2_5 : Row := ⟨123.144, 0, 9429.45, 855517539834100, 0.744607, (-1.25963)⟩
def k2_6 : Row := ⟨157.948, 0, 17606, 807579751812568842240, 0.853549, (-1.35284)⟩
def k2_7 : Row := ⟨196.337, 0, 31422.3, 4156081321018229756474163200, 0.955782, (-1.44448)⟩
theorem wk2_0_1 : partsT (joint) ⟨3, 0, 40⟩ k2_0 0 (.n (.n (.n .l .l) .l) (.n .l .l)) 748365513 753232253 = true := by decide +kernel
theorem wk2_0_2 : partsT (joint) ⟨3, 0, 40⟩ k2_0 0 (.n (.n .l .l) (.n .l (.n (.n (.n .l (.n .l .l)) .l) .l))) 753232253 758098993 = true := by decide +kernel
theorem wk2_0_3 : partsT (joint) ⟨3, 0, 40⟩ k2_0 0 .l 758098993 767832473 = true := by decide +kernel
theorem vk2_0 : rowOK (joint) ⟨3, 0, 40⟩ (230/100) (251/100) 0 k2_0 = true :=
  rowOK_of_tree (Q1 := 748365513) (Q2 := 767832473) (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n (.n (.n .l (.n .l .l)) .l) .l)))) .l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 758098993) (by decide +kernel) (partsT_node (m := 753232253) (by decide +kernel) wk2_0_1 wk2_0_2) wk2_0_3)
theorem wk2_1_1 : partsT (joint) ⟨3, 0, 40⟩ k2_1 k2_0.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 748365513 758098993 = true := by decide +kernel
theorem wk2_1_2 : partsT (joint) ⟨3, 0, 40⟩ k2_1 k2_0.Xb (.n (.n .l .l) (.n .l .l)) 758098993 762965733 = true := by decide +kernel
theorem wk2_1_3 : partsT (joint) ⟨3, 0, 40⟩ k2_1 k2_0.Xb (.n (.n (.n .l .l) (.n .l .l)) .l) 762965733 767832473 = true := by decide +kernel
theorem vk2_1 : rowOK (joint) ⟨3, 0, 40⟩ (230/100) (251/100) k2_0.Xb k2_1 = true :=
  rowOK_of_tree (Q1 := 748365513) (Q2 := 767832473) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 758098993) (by decide +kernel) wk2_1_1 (partsT_node (m := 762965733) (by decide +kernel) wk2_1_2 wk2_1_3))
theorem wk2_2_1 : partsT (joint) ⟨3, 0, 40⟩ k2_2 k2_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 748365513 758098993 = true := by decide +kernel
theorem wk2_2_2 : partsT (joint) ⟨3, 0, 40⟩ k2_2 k2_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 758098993 767832473 = true := by decide +kernel
theorem vk2_2 : rowOK (joint) ⟨3, 0, 40⟩ (230/100) (251/100) k2_1.Xb k2_2 = true :=
  rowOK_of_tree (Q1 := 748365513) (Q2 := 767832473) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 758098993) (by decide +kernel) wk2_2_1 wk2_2_2)
theorem wk2_3_1 : partsT (joint) ⟨3, 0, 40⟩ k2_3 k2_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 748365513 753232253 = true := by decide +kernel
theorem wk2_3_2 : partsT (joint) ⟨3, 0, 40⟩ k2_3 k2_2.Xb (.n (.n .l .l) (.n .l .l)) 753232253 758098993 = true := by decide +kernel
theorem wk2_3_3 : partsT (joint) ⟨3, 0, 40⟩ k2_3 k2_2.Xb (.n (.n .l .l) (.n .l .l)) 758098993 762965733 = true := by decide +kernel
theorem wk2_3_4 : partsT (joint) ⟨3, 0, 40⟩ k2_3 k2_2.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 762965733 767832473 = true := by decide +kernel
theorem vk2_3 : rowOK (joint) ⟨3, 0, 40⟩ (230/100) (251/100) k2_2.Xb k2_3 = true :=
  rowOK_of_tree (Q1 := 748365513) (Q2 := 767832473) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 758098993) (by decide +kernel) (partsT_node (m := 753232253) (by decide +kernel) wk2_3_1 wk2_3_2) (partsT_node (m := 762965733) (by decide +kernel) wk2_3_3 wk2_3_4))
theorem wk2_4_1 : partsT (joint) ⟨3, 0, 40⟩ k2_4 k2_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 748365513 758098993 = true := by decide +kernel
theorem wk2_4_2 : partsT (joint) ⟨3, 0, 40⟩ k2_4 k2_3.Xb (.n (.n .l .l) (.n .l .l)) 758098993 762965733 = true := by decide +kernel
theorem wk2_4_3 : partsT (joint) ⟨3, 0, 40⟩ k2_4 k2_3.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))) 762965733 767832473 = true := by decide +kernel
theorem vk2_4 : rowOK (joint) ⟨3, 0, 40⟩ (230/100) (251/100) k2_3.Xb k2_4 = true :=
  rowOK_of_tree (Q1 := 748365513) (Q2 := 767832473) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 758098993) (by decide +kernel) wk2_4_1 (partsT_node (m := 762965733) (by decide +kernel) wk2_4_2 wk2_4_3))
theorem wk2_5_1 : partsT (joint) ⟨3, 0, 40⟩ k2_5 k2_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 748365513 758098993 = true := by decide +kernel
theorem wk2_5_2 : partsT (joint) ⟨3, 0, 40⟩ k2_5 k2_4.Xb (.n (.n .l .l) (.n .l .l)) 758098993 762965733 = true := by decide +kernel
theorem wk2_5_3 : partsT (joint) ⟨3, 0, 40⟩ k2_5 k2_4.Xb (.n (.n .l .l) (.n .l .l)) 762965733 765399103 = true := by decide +kernel
theorem wk2_5_4 : partsT (joint) ⟨3, 0, 40⟩ k2_5 k2_4.Xb (.n (.n .l .l) (.n .l .l)) 765399103 766615788 = true := by decide +kernel
theorem wk2_5_5 : partsT (joint) ⟨3, 0, 40⟩ k2_5 k2_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 766615788 767832473 = true := by decide +kernel
theorem vk2_5 : rowOK (joint) ⟨3, 0, 40⟩ (230/100) (251/100) k2_4.Xb k2_5 = true :=
  rowOK_of_tree (Q1 := 748365513) (Q2 := 767832473) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 758098993) (by decide +kernel) wk2_5_1 (partsT_node (m := 762965733) (by decide +kernel) wk2_5_2 (partsT_node (m := 765399103) (by decide +kernel) wk2_5_3 (partsT_node (m := 766615788) (by decide +kernel) wk2_5_4 wk2_5_5))))
theorem wk2_6_1 : partsT (joint) ⟨3, 0, 40⟩ k2_6 k2_5.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 748365513 758098993 = true := by decide +kernel
theorem wk2_6_2 : partsT (joint) ⟨3, 0, 40⟩ k2_6 k2_5.Xb (.n (.n .l .l) (.n .l .l)) 758098993 762965733 = true := by decide +kernel
theorem wk2_6_3 : partsT (joint) ⟨3, 0, 40⟩ k2_6 k2_5.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 762965733 767832473 = true := by decide +kernel
theorem vk2_6 : rowOK (joint) ⟨3, 0, 40⟩ (230/100) (251/100) k2_5.Xb k2_6 = true :=
  rowOK_of_tree (Q1 := 748365513) (Q2 := 767832473) (.n (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 758098993) (by decide +kernel) wk2_6_1 (partsT_node (m := 762965733) (by decide +kernel) wk2_6_2 wk2_6_3))
theorem wk2_7_1 : partsT (joint) ⟨3, 0, 40⟩ k2_7 k2_6.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 748365513 758098993 = true := by decide +kernel
theorem wk2_7_2 : partsT (joint) ⟨3, 0, 40⟩ k2_7 k2_6.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 758098993 767832473 = true := by decide +kernel
theorem vk2_7 : rowOK (joint) ⟨3, 0, 40⟩ (230/100) (251/100) k2_6.Xb k2_7 = true :=
  rowOK_of_tree (Q1 := 748365513) (Q2 := 767832473) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 758098993) (by decide +kernel) wk2_7_1 wk2_7_2)
def k2 : Block := ⟨230/100, 251/100, ⟨3, 0, 40⟩, joint, [k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7]⟩
theorem ok_k2 : k2.ok = true :=
  block_ok (by decide +kernel) (rows_cons vk2_0 (rows_cons vk2_1 (rows_cons vk2_2 (rows_cons vk2_3 (rows_cons vk2_4 (rows_cons vk2_5 (rows_cons vk2_6 (rows_cons vk2_7 ((rows_end (by decide +kernel)))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_k2

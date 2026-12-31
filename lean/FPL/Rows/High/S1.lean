import FPL.Rows.High.Check
/-! Activities 33/100 to 35/100, two separate budgets theta <= 13/20, omega <= 7/8 (5.6(a)); region W >= 3, 0 <= V < 40.
Rows (Xb, b, v, J, A, Lambda) found by linear programming (floating point); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def s1_0 : Row := ⟨15.5983, 0.0000000000000000279418, 39.2169, 49.1051, 0.274208, 0.443263⟩
def s1_1 : Row := ⟨22.3161, 0.0025825, 82.0355, 100.238, 0.144972, 0.393315⟩
def s1_2 : Row := ⟨34.6266, 0.00662281, 236.367, 446, 0.0858438, 0.254648⟩
def s1_3 : Row := ⟨56.4096, 0.00720034, 770.807, 7363.49, 0.0875448, 0.154264⟩
def s1_4 : Row := ⟨94.5967, 0.00579961, 2697.62, 1377149, 0.122997, 0.094775⟩
def s1_5 : Row := ⟨162.415, 0.00359898, 9908.88, 14085429987, 0.127359, 0.0438748⟩
def s1_6 : Row := ⟨214.413, 0.00388243, 24951.3, 42824668983158624, 0.0919524, 0.625032⟩
theorem ws1_0_1 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 266417144 272397327 = true := by decide +kernel
theorem ws1_0_2 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 272397327 278377510 = true := by decide +kernel
theorem vs1_0 : rowOK (sep (13/20) (7/8)) ⟨3, 0, 40⟩ (33/100) (35/100) 0 s1_0 = true :=
  rowOK_of_tree (Q1 := 266417144) (Q2 := 278377510) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 272397327) (by decide +kernel) ws1_0_1 ws1_0_2)
theorem ws1_1_1 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_1 s1_0.Xb (.n (.n .l .l) (.n .l .l)) 266417144 272397327 = true := by decide +kernel
theorem ws1_1_2 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_1 s1_0.Xb (.n (.n .l .l) (.n .l .l)) 272397327 275387418 = true := by decide +kernel
theorem ws1_1_3 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_1 s1_0.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) 275387418 278377510 = true := by decide +kernel
theorem vs1_1 : rowOK (sep (13/20) (7/8)) ⟨3, 0, 40⟩ (33/100) (35/100) s1_0.Xb s1_1 = true :=
  rowOK_of_tree (Q1 := 266417144) (Q2 := 278377510) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 272397327) (by decide +kernel) ws1_1_1 (partsT_node (m := 275387418) (by decide +kernel) ws1_1_2 ws1_1_3))
theorem ws1_2_1 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_2 s1_1.Xb (.n (.n .l .l) (.n .l .l)) 266417144 272397327 = true := by decide +kernel
theorem ws1_2_2 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_2 s1_1.Xb (.n (.n .l .l) (.n .l .l)) 272397327 275387418 = true := by decide +kernel
theorem ws1_2_3 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_2 s1_1.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 275387418 278377510 = true := by decide +kernel
theorem vs1_2 : rowOK (sep (13/20) (7/8)) ⟨3, 0, 40⟩ (33/100) (35/100) s1_1.Xb s1_2 = true :=
  rowOK_of_tree (Q1 := 266417144) (Q2 := 278377510) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 272397327) (by decide +kernel) ws1_2_1 (partsT_node (m := 275387418) (by decide +kernel) ws1_2_2 ws1_2_3))
theorem ws1_3_1 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_3 s1_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l (.n .l .l))) 266417144 272397327 = true := by decide +kernel
theorem ws1_3_2 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_3 s1_2.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) 272397327 275387418 = true := by decide +kernel
theorem ws1_3_3 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_3 s1_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 275387418 276882464 = true := by decide +kernel
theorem ws1_3_4 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_3 s1_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 276882464 278377510 = true := by decide +kernel
theorem vs1_3 : rowOK (sep (13/20) (7/8)) ⟨3, 0, 40⟩ (33/100) (35/100) s1_2.Xb s1_3 = true :=
  rowOK_of_tree (Q1 := 266417144) (Q2 := 278377510) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l (.n .l .l))) (.n (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 272397327) (by decide +kernel) ws1_3_1 (partsT_node (m := 275387418) (by decide +kernel) ws1_3_2 (partsT_node (m := 276882464) (by decide +kernel) ws1_3_3 ws1_3_4)))
theorem ws1_4_1 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_4 s1_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 266417144 272397327 = true := by decide +kernel
theorem ws1_4_2 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_4 s1_3.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 272397327 275387418 = true := by decide +kernel
theorem ws1_4_3 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_4 s1_3.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 275387418 278377510 = true := by decide +kernel
theorem vs1_4 : rowOK (sep (13/20) (7/8)) ⟨3, 0, 40⟩ (33/100) (35/100) s1_3.Xb s1_4 = true :=
  rowOK_of_tree (Q1 := 266417144) (Q2 := 278377510) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 272397327) (by decide +kernel) ws1_4_1 (partsT_node (m := 275387418) (by decide +kernel) ws1_4_2 ws1_4_3))
theorem ws1_5_1 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_5 s1_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 266417144 272397327 = true := by decide +kernel
theorem ws1_5_2 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_5 s1_4.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 272397327 278377510 = true := by decide +kernel
theorem vs1_5 : rowOK (sep (13/20) (7/8)) ⟨3, 0, 40⟩ (33/100) (35/100) s1_4.Xb s1_5 = true :=
  rowOK_of_tree (Q1 := 266417144) (Q2 := 278377510) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 272397327) (by decide +kernel) ws1_5_1 ws1_5_2)
theorem ws1_6_1 : partsT (sep (13/20) (7/8)) ⟨3, 0, 40⟩ s1_6 s1_5.Xb (.n .l .l) 266417144 278377510 = true := by decide +kernel
theorem vs1_6 : rowOK (sep (13/20) (7/8)) ⟨3, 0, 40⟩ (33/100) (35/100) s1_5.Xb s1_6 = true :=
  rowOK_of_tree (Q1 := 266417144) (Q2 := 278377510) (.n .l .l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ws1_6_1
def s1 : Block := ⟨33/100, 35/100, ⟨3, 0, 40⟩, sep (13/20) (7/8), [s1_0, s1_1, s1_2, s1_3, s1_4, s1_5, s1_6]⟩
theorem ok_s1 : s1.ok = true :=
  block_ok (by decide +kernel) (rows_cons vs1_0 (rows_cons vs1_1 (rows_cons vs1_2 (rows_cons vs1_3 (rows_cons vs1_4 (rows_cons vs1_5 (rows_cons vs1_6 ((rows_end (by decide +kernel))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_s1

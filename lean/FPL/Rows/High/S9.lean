import FPL.Rows.High.Check
/-! Activities 251/100 to 268/100, sep (111/200) (8/5), region W >= 3, 0 <= V < 40. S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High
def s9_0 : Row := ⟨50.4966, 0.0315174, 793.015, 13611765, 0.273047, (-0.568985)⟩
def s9_1 : Row := ⟨69.6641, 0.0236245, 1600.8, 5744919030, 0.339397, (-0.590911)⟩
def s9_2 : Row := ⟨101.127, 0.0170473, 3817.44, 19657583328266, 0.411652, (-0.588914)⟩
def s9_3 : Row := ⟨149.945, 0.0122382, 10044.1, 10331036541680230400, 0.468959, (-0.580586)⟩
def s9_4 : Row := ⟨202.126, 0.00816512, 22137.7, 16628057348138595624377384960, 0.317865, (-0.597572)⟩
theorem ws9_0_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s9_0 0 (.n (.n .l .l) (.n .l .l)) 767832472 771365392 = true := by decide +kernel
theorem ws9_0_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s9_0 0 (.n (.n (.n .l (.n .l .l)) .l) .l) 771365392 774898313 = true := by decide +kernel
theorem ws9_0_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s9_0 0 .l 774898313 781964155 = true := by decide +kernel
theorem vs9_0 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (251/100) (268/100) 0 s9_0 = true :=
  rowOK_of_tree (Q1 := 767832472) (Q2 := 781964155) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l (.n .l .l)) .l) .l)) .l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 774898313) (by decide +kernel) (partsT_node (m := 771365392) (by decide +kernel) ws9_0_1 ws9_0_2) ws9_0_3)
theorem ws9_1_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s9_1 s9_0.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 767832472 774898313 = true := by decide +kernel
theorem ws9_1_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s9_1 s9_0.Xb (.n (.n (.n (.n .l (.n (.n (.n .l .l) .l) .l)) .l) .l) .l) 774898313 781964155 = true := by decide +kernel
theorem vs9_1 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (251/100) (268/100) s9_0.Xb s9_1 = true :=
  rowOK_of_tree (Q1 := 767832472) (Q2 := 781964155) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n (.n (.n .l (.n (.n (.n .l .l) .l) .l)) .l) .l) .l)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 774898313) (by decide +kernel) ws9_1_1 ws9_1_2)
theorem ws9_2_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s9_2 s9_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 767832472 771365392 = true := by decide +kernel
theorem ws9_2_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s9_2 s9_1.Xb (.n (.n .l .l) (.n .l .l)) 771365392 774898313 = true := by decide +kernel
theorem ws9_2_3 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s9_2 s9_1.Xb (.n .l .l) 774898313 776664773 = true := by decide +kernel
theorem ws9_2_4 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s9_2 s9_1.Xb .l 776664773 777548003 = true := by decide +kernel
theorem ws9_2_5 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s9_2 s9_1.Xb (.n .l (.n (.n .l (.n (.n .l (.n .l (.n .l .l))) .l)) .l)) 777548003 778431234 = true := by decide +kernel
theorem ws9_2_6 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s9_2 s9_1.Xb .l 778431234 781964155 = true := by decide +kernel
theorem vs9_2 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (251/100) (268/100) s9_1.Xb s9_2 = true :=
  rowOK_of_tree (Q1 := 767832472) (Q2 := 781964155) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l (.n (.n .l (.n (.n .l (.n .l (.n .l .l))) .l)) .l)))) .l)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 774898313) (by decide +kernel) (partsT_node (m := 771365392) (by decide +kernel) ws9_2_1 ws9_2_2) (partsT_node (m := 778431234) (by decide +kernel) (partsT_node (m := 776664773) (by decide +kernel) ws9_2_3 (partsT_node (m := 777548003) (by decide +kernel) ws9_2_4 ws9_2_5)) ws9_2_6))
theorem ws9_3_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s9_3 s9_2.Xb (.n (.n .l .l) (.n .l .l)) 767832472 774898313 = true := by decide +kernel
theorem ws9_3_2 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s9_3 s9_2.Xb (.n (.n .l (.n .l .l)) (.n (.n .l (.n .l .l)) .l)) 774898313 781964155 = true := by decide +kernel
theorem vs9_3 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (251/100) (268/100) s9_2.Xb s9_3 = true :=
  rowOK_of_tree (Q1 := 767832472) (Q2 := 781964155) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l (.n .l .l)) .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 774898313) (by decide +kernel) ws9_3_1 ws9_3_2)
theorem ws9_4_1 : partsT (sep (111/200) (8/5)) ⟨3, 0, 40⟩ s9_4 s9_3.Xb (.n (.n .l .l) (.n .l .l)) 767832472 781964155 = true := by decide +kernel
theorem vs9_4 : rowOK (sep (111/200) (8/5)) ⟨3, 0, 40⟩ (251/100) (268/100) s9_3.Xb s9_4 = true :=
  rowOK_of_tree (Q1 := 767832472) (Q2 := 781964155) (.n (.n .l .l) (.n .l .l)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ws9_4_1
def s9 : Block := ⟨251/100, 268/100, ⟨3, 0, 40⟩, sep (111/200) (8/5), [s9_0, s9_1, s9_2, s9_3, s9_4]⟩
theorem ok_s9 : s9.ok = true :=
  block_ok (by decide +kernel) (rows_cons vs9_0 (rows_cons vs9_1 (rows_cons vs9_2 (rows_cons vs9_3 (rows_cons vs9_4 ((rows_end (by decide +kernel))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_s9

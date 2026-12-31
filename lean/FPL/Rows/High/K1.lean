import FPL.Rows.High.Check
/-! Activities 2 to 230/100, joint, region W >= 3, 6 <= V < 40. S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High
def k1_0 : Row := ⟨41.0335, 0, 411.297, 319854, 0.358754, (-0.673916)⟩
def k1_1 : Row := ⟨63.0353, 0, 1498.93, 113879415, 0.549899, (-0.99069)⟩
def k1_2 : Row := ⟨91.0453, 0, 4612.81, 5624744236, 0.697426, (-1.17403)⟩
def k1_3 : Row := ⟨124.726, 0, 10874.5, 1113897346633464, 0.865032, (-1.34628)⟩
def k1_4 : Row := ⟨163.056, 0, 21332.8, 4646560614342987874304, 1.00254, (-1.4563)⟩
def k1_5 : Row := ⟨189.392, 0, 28584.1, 159046642726221727257010896896, 0.647855, (-1.12171)⟩
theorem wk1_0_1 : partsT (joint) ⟨3, 6, 40⟩ k1_0 0 (.n (.n (.n .l .l) .l) (.n .l .l)) 715827882 732096698 = true := by decide +kernel
theorem wk1_0_2 : partsT (joint) ⟨3, 6, 40⟩ k1_0 0 (.n (.n .l .l) (.n .l (.n .l (.n .l .l)))) 732096698 748365514 = true := by decide +kernel
theorem vk1_0 : rowOK (joint) ⟨3, 6, 40⟩ (2) (230/100) 0 k1_0 = true :=
  rowOK_of_tree (Q1 := 715827882) (Q2 := 748365514) (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 732096698) (by decide +kernel) wk1_0_1 wk1_0_2)
theorem wk1_1_1 : partsT (joint) ⟨3, 6, 40⟩ k1_1 k1_0.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 715827882 732096698 = true := by decide +kernel
theorem wk1_1_2 : partsT (joint) ⟨3, 6, 40⟩ k1_1 k1_0.Xb (.n (.n .l .l) (.n .l .l)) 732096698 740231106 = true := by decide +kernel
theorem wk1_1_3 : partsT (joint) ⟨3, 6, 40⟩ k1_1 k1_0.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 740231106 748365514 = true := by decide +kernel
theorem vk1_1 : rowOK (joint) ⟨3, 6, 40⟩ (2) (230/100) k1_0.Xb k1_1 = true :=
  rowOK_of_tree (Q1 := 715827882) (Q2 := 748365514) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 732096698) (by decide +kernel) wk1_1_1 (partsT_node (m := 740231106) (by decide +kernel) wk1_1_2 wk1_1_3))
theorem wk1_2_1 : partsT (joint) ⟨3, 6, 40⟩ k1_2 k1_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 715827882 732096698 = true := by decide +kernel
theorem wk1_2_2 : partsT (joint) ⟨3, 6, 40⟩ k1_2 k1_1.Xb (.n (.n .l .l) (.n .l .l)) 732096698 740231106 = true := by decide +kernel
theorem wk1_2_3 : partsT (joint) ⟨3, 6, 40⟩ k1_2 k1_1.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 740231106 748365514 = true := by decide +kernel
theorem vk1_2 : rowOK (joint) ⟨3, 6, 40⟩ (2) (230/100) k1_1.Xb k1_2 = true :=
  rowOK_of_tree (Q1 := 715827882) (Q2 := 748365514) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 732096698) (by decide +kernel) wk1_2_1 (partsT_node (m := 740231106) (by decide +kernel) wk1_2_2 wk1_2_3))
theorem wk1_3_1 : partsT (joint) ⟨3, 6, 40⟩ k1_3 k1_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 715827882 717861484 = true := by decide +kernel
theorem wk1_3_2 : partsT (joint) ⟨3, 6, 40⟩ k1_3 k1_2.Xb (.n (.n .l .l) (.n .l .l)) 717861484 719895086 = true := by decide +kernel
theorem wk1_3_3 : partsT (joint) ⟨3, 6, 40⟩ k1_3 k1_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 719895086 723962290 = true := by decide +kernel
theorem wk1_3_4 : partsT (joint) ⟨3, 6, 40⟩ k1_3 k1_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 723962290 732096698 = true := by decide +kernel
theorem wk1_3_5 : partsT (joint) ⟨3, 6, 40⟩ k1_3 k1_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 732096698 740231106 = true := by decide +kernel
theorem wk1_3_6 : partsT (joint) ⟨3, 6, 40⟩ k1_3 k1_2.Xb (.n (.n .l .l) (.n .l .l)) 740231106 744298310 = true := by decide +kernel
theorem wk1_3_7 : partsT (joint) ⟨3, 6, 40⟩ k1_3 k1_2.Xb (.n (.n .l .l) (.n .l .l)) 744298310 746331912 = true := by decide +kernel
theorem wk1_3_8 : partsT (joint) ⟨3, 6, 40⟩ k1_3 k1_2.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 746331912 748365514 = true := by decide +kernel
theorem vk1_3 : rowOK (joint) ⟨3, 6, 40⟩ (2) (230/100) k1_2.Xb k1_3 = true :=
  rowOK_of_tree (Q1 := 715827882) (Q2 := 748365514) (.n (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 732096698) (by decide +kernel) (partsT_node (m := 723962290) (by decide +kernel) (partsT_node (m := 719895086) (by decide +kernel) (partsT_node (m := 717861484) (by decide +kernel) wk1_3_1 wk1_3_2) wk1_3_3) wk1_3_4) (partsT_node (m := 740231106) (by decide +kernel) wk1_3_5 (partsT_node (m := 744298310) (by decide +kernel) wk1_3_6 (partsT_node (m := 746331912) (by decide +kernel) wk1_3_7 wk1_3_8))))
theorem wk1_4_1 : partsT (joint) ⟨3, 6, 40⟩ k1_4 k1_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 715827882 723962290 = true := by decide +kernel
theorem wk1_4_2 : partsT (joint) ⟨3, 6, 40⟩ k1_4 k1_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 723962290 732096698 = true := by decide +kernel
theorem wk1_4_3 : partsT (joint) ⟨3, 6, 40⟩ k1_4 k1_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 732096698 740231106 = true := by decide +kernel
theorem wk1_4_4 : partsT (joint) ⟨3, 6, 40⟩ k1_4 k1_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 740231106 748365514 = true := by decide +kernel
theorem vk1_4 : rowOK (joint) ⟨3, 6, 40⟩ (2) (230/100) k1_3.Xb k1_4 = true :=
  rowOK_of_tree (Q1 := 715827882) (Q2 := 748365514) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 732096698) (by decide +kernel) (partsT_node (m := 723962290) (by decide +kernel) wk1_4_1 wk1_4_2) (partsT_node (m := 740231106) (by decide +kernel) wk1_4_3 wk1_4_4))
theorem wk1_5_1 : partsT (joint) ⟨3, 6, 40⟩ k1_5 k1_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 715827882 748365514 = true := by decide +kernel
theorem vk1_5 : rowOK (joint) ⟨3, 6, 40⟩ (2) (230/100) k1_4.Xb k1_5 = true :=
  rowOK_of_tree (Q1 := 715827882) (Q2 := 748365514) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) wk1_5_1
def k1 : Block := ⟨2, 230/100, ⟨3, 6, 40⟩, joint, [k1_0, k1_1, k1_2, k1_3, k1_4, k1_5]⟩
theorem ok_k1 : k1.ok = true :=
  block_ok (by decide +kernel) (rows_cons vk1_0 (rows_cons vk1_1 (rows_cons vk1_2 (rows_cons vk1_3 (rows_cons vk1_4 (rows_cons vk1_5 ((rows_end (by decide +kernel)))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_k1

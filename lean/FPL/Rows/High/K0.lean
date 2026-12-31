import FPL.Rows.High.Check
/-! Activities 121/100 to 2, joint, region W >= 3, 6 <= V < 40. S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High
def k0_0 : Row := ⟨32.7007, 0, 327.622, 34777, 0.185448, (-0.28674)⟩
def k0_1 : Row := ⟨47.605, 0, 841.154, 931717, 0.373648, (-0.353071)⟩
def k0_2 : Row := ⟨69.6971, 0, 2771.18, 394446596, 0.577994, (-0.696488)⟩
def k0_3 : Row := ⟨96.4962, 0, 7010.16, 81391365276, 0.724299, (-0.887003)⟩
def k0_4 : Row := ⟨127.468, 0, 14310, 16894176937111900, 0.881813, (-1.03257)⟩
def k0_5 : Row := ⟨162.953, 0, 28765.3, 23588949599677776396288, 1.02173, (-1.1722)⟩
def k0_6 : Row := ⟨180.001, 0, 31565.5, 644641244218367626332040331264, 0.538096, (-0.72171)⟩
theorem wk0_0_1 : partsT (joint) ⟨3, 6, 40⟩ k0_0 0 (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) 587885795 619871317 = true := by decide +kernel
theorem wk0_0_2 : partsT (joint) ⟨3, 6, 40⟩ k0_0 0 (.n (.n .l .l) .l) 619871317 651856839 = true := by decide +kernel
theorem wk0_0_3 : partsT (joint) ⟨3, 6, 40⟩ k0_0 0 (.n .l (.n .l .l)) 651856839 683842361 = true := by decide +kernel
theorem wk0_0_4 : partsT (joint) ⟨3, 6, 40⟩ k0_0 0 (.n .l (.n .l .l)) 683842361 699835122 = true := by decide +kernel
theorem wk0_0_5 : partsT (joint) ⟨3, 6, 40⟩ k0_0 0 (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l (.n .l .l))))) 699835122 715827883 = true := by decide +kernel
theorem vk0_0 : rowOK (joint) ⟨3, 6, 40⟩ (121/100) (2) 0 k0_0 = true :=
  rowOK_of_tree (Q1 := 587885795) (Q2 := 715827883) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l (.n .l .l)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 651856839) (by decide +kernel) (partsT_node (m := 619871317) (by decide +kernel) wk0_0_1 wk0_0_2) (partsT_node (m := 683842361) (by decide +kernel) wk0_0_3 (partsT_node (m := 699835122) (by decide +kernel) wk0_0_4 wk0_0_5)))
theorem wk0_1_1 : partsT (joint) ⟨3, 6, 40⟩ k0_1 k0_0.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 587885795 619871317 = true := by decide +kernel
theorem wk0_1_2 : partsT (joint) ⟨3, 6, 40⟩ k0_1 k0_0.Xb (.n (.n .l .l) (.n .l .l)) 619871317 651856839 = true := by decide +kernel
theorem wk0_1_3 : partsT (joint) ⟨3, 6, 40⟩ k0_1 k0_0.Xb (.n (.n .l .l) (.n .l .l)) 651856839 683842361 = true := by decide +kernel
theorem wk0_1_4 : partsT (joint) ⟨3, 6, 40⟩ k0_1 k0_0.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))) 683842361 715827883 = true := by decide +kernel
theorem vk0_1 : rowOK (joint) ⟨3, 6, 40⟩ (121/100) (2) k0_0.Xb k0_1 = true :=
  rowOK_of_tree (Q1 := 587885795) (Q2 := 715827883) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 651856839) (by decide +kernel) (partsT_node (m := 619871317) (by decide +kernel) wk0_1_1 wk0_1_2) (partsT_node (m := 683842361) (by decide +kernel) wk0_1_3 wk0_1_4))
theorem wk0_2_1 : partsT (joint) ⟨3, 6, 40⟩ k0_2 k0_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 587885795 603878556 = true := by decide +kernel
theorem wk0_2_2 : partsT (joint) ⟨3, 6, 40⟩ k0_2 k0_1.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 603878556 619871317 = true := by decide +kernel
theorem wk0_2_3 : partsT (joint) ⟨3, 6, 40⟩ k0_2 k0_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 619871317 651856839 = true := by decide +kernel
theorem wk0_2_4 : partsT (joint) ⟨3, 6, 40⟩ k0_2 k0_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 651856839 683842361 = true := by decide +kernel
theorem wk0_2_5 : partsT (joint) ⟨3, 6, 40⟩ k0_2 k0_1.Xb (.n (.n .l .l) (.n .l .l)) 683842361 699835122 = true := by decide +kernel
theorem wk0_2_6 : partsT (joint) ⟨3, 6, 40⟩ k0_2 k0_1.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) 699835122 715827883 = true := by decide +kernel
theorem vk0_2 : rowOK (joint) ⟨3, 6, 40⟩ (121/100) (2) k0_1.Xb k0_2 = true :=
  rowOK_of_tree (Q1 := 587885795) (Q2 := 715827883) (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 651856839) (by decide +kernel) (partsT_node (m := 619871317) (by decide +kernel) (partsT_node (m := 603878556) (by decide +kernel) wk0_2_1 wk0_2_2) wk0_2_3) (partsT_node (m := 683842361) (by decide +kernel) wk0_2_4 (partsT_node (m := 699835122) (by decide +kernel) wk0_2_5 wk0_2_6)))
theorem wk0_3_1 : partsT (joint) ⟨3, 6, 40⟩ k0_3 k0_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 587885795 595882175 = true := by decide +kernel
theorem wk0_3_2 : partsT (joint) ⟨3, 6, 40⟩ k0_3 k0_2.Xb (.n (.n .l .l) (.n .l .l)) 595882175 603878556 = true := by decide +kernel
theorem wk0_3_3 : partsT (joint) ⟨3, 6, 40⟩ k0_3 k0_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 603878556 619871317 = true := by decide +kernel
theorem wk0_3_4 : partsT (joint) ⟨3, 6, 40⟩ k0_3 k0_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 619871317 651856839 = true := by decide +kernel
theorem wk0_3_5 : partsT (joint) ⟨3, 6, 40⟩ k0_3 k0_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 651856839 683842361 = true := by decide +kernel
theorem wk0_3_6 : partsT (joint) ⟨3, 6, 40⟩ k0_3 k0_2.Xb (.n (.n .l .l) (.n .l .l)) 683842361 699835122 = true := by decide +kernel
theorem wk0_3_7 : partsT (joint) ⟨3, 6, 40⟩ k0_3 k0_2.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) 699835122 715827883 = true := by decide +kernel
theorem vk0_3 : rowOK (joint) ⟨3, 6, 40⟩ (121/100) (2) k0_2.Xb k0_3 = true :=
  rowOK_of_tree (Q1 := 587885795) (Q2 := 715827883) (.n (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 651856839) (by decide +kernel) (partsT_node (m := 619871317) (by decide +kernel) (partsT_node (m := 603878556) (by decide +kernel) (partsT_node (m := 595882175) (by decide +kernel) wk0_3_1 wk0_3_2) wk0_3_3) wk0_3_4) (partsT_node (m := 683842361) (by decide +kernel) wk0_3_5 (partsT_node (m := 699835122) (by decide +kernel) wk0_3_6 wk0_3_7)))
theorem wk0_4_1 : partsT (joint) ⟨3, 6, 40⟩ k0_4 k0_3.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 587885795 595882175 = true := by decide +kernel
theorem wk0_4_2 : partsT (joint) ⟨3, 6, 40⟩ k0_4 k0_3.Xb (.n (.n .l .l) (.n .l .l)) 595882175 603878556 = true := by decide +kernel
theorem wk0_4_3 : partsT (joint) ⟨3, 6, 40⟩ k0_4 k0_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 603878556 619871317 = true := by decide +kernel
theorem wk0_4_4 : partsT (joint) ⟨3, 6, 40⟩ k0_4 k0_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 619871317 651856839 = true := by decide +kernel
theorem wk0_4_5 : partsT (joint) ⟨3, 6, 40⟩ k0_4 k0_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 651856839 683842361 = true := by decide +kernel
theorem wk0_4_6 : partsT (joint) ⟨3, 6, 40⟩ k0_4 k0_3.Xb (.n (.n .l .l) (.n .l .l)) 683842361 699835122 = true := by decide +kernel
theorem wk0_4_7 : partsT (joint) ⟨3, 6, 40⟩ k0_4 k0_3.Xb (.n (.n .l .l) (.n .l .l)) 699835122 707831502 = true := by decide +kernel
theorem wk0_4_8 : partsT (joint) ⟨3, 6, 40⟩ k0_4 k0_3.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 707831502 715827883 = true := by decide +kernel
theorem vk0_4 : rowOK (joint) ⟨3, 6, 40⟩ (121/100) (2) k0_3.Xb k0_4 = true :=
  rowOK_of_tree (Q1 := 587885795) (Q2 := 715827883) (.n (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 651856839) (by decide +kernel) (partsT_node (m := 619871317) (by decide +kernel) (partsT_node (m := 603878556) (by decide +kernel) (partsT_node (m := 595882175) (by decide +kernel) wk0_4_1 wk0_4_2) wk0_4_3) wk0_4_4) (partsT_node (m := 683842361) (by decide +kernel) wk0_4_5 (partsT_node (m := 699835122) (by decide +kernel) wk0_4_6 (partsT_node (m := 707831502) (by decide +kernel) wk0_4_7 wk0_4_8))))
theorem wk0_5_1 : partsT (joint) ⟨3, 6, 40⟩ k0_5 k0_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 587885795 595882175 = true := by decide +kernel
theorem wk0_5_2 : partsT (joint) ⟨3, 6, 40⟩ k0_5 k0_4.Xb (.n (.n .l .l) (.n .l .l)) 595882175 603878556 = true := by decide +kernel
theorem wk0_5_3 : partsT (joint) ⟨3, 6, 40⟩ k0_5 k0_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 603878556 619871317 = true := by decide +kernel
theorem wk0_5_4 : partsT (joint) ⟨3, 6, 40⟩ k0_5 k0_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 619871317 635864078 = true := by decide +kernel
theorem wk0_5_5 : partsT (joint) ⟨3, 6, 40⟩ k0_5 k0_4.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 635864078 651856839 = true := by decide +kernel
theorem wk0_5_6 : partsT (joint) ⟨3, 6, 40⟩ k0_5 k0_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 651856839 683842361 = true := by decide +kernel
theorem wk0_5_7 : partsT (joint) ⟨3, 6, 40⟩ k0_5 k0_4.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 683842361 699835122 = true := by decide +kernel
theorem wk0_5_8 : partsT (joint) ⟨3, 6, 40⟩ k0_5 k0_4.Xb (.n (.n .l .l) (.n .l .l)) 699835122 707831502 = true := by decide +kernel
theorem wk0_5_9 : partsT (joint) ⟨3, 6, 40⟩ k0_5 k0_4.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 707831502 715827883 = true := by decide +kernel
theorem vk0_5 : rowOK (joint) ⟨3, 6, 40⟩ (121/100) (2) k0_4.Xb k0_5 = true :=
  rowOK_of_tree (Q1 := 587885795) (Q2 := 715827883) (.n (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 651856839) (by decide +kernel) (partsT_node (m := 619871317) (by decide +kernel) (partsT_node (m := 603878556) (by decide +kernel) (partsT_node (m := 595882175) (by decide +kernel) wk0_5_1 wk0_5_2) wk0_5_3) (partsT_node (m := 635864078) (by decide +kernel) wk0_5_4 wk0_5_5)) (partsT_node (m := 683842361) (by decide +kernel) wk0_5_6 (partsT_node (m := 699835122) (by decide +kernel) wk0_5_7 (partsT_node (m := 707831502) (by decide +kernel) wk0_5_8 wk0_5_9))))
theorem wk0_6_1 : partsT (joint) ⟨3, 6, 40⟩ k0_6 k0_5.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 587885795 651856839 = true := by decide +kernel
theorem wk0_6_2 : partsT (joint) ⟨3, 6, 40⟩ k0_6 k0_5.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 651856839 715827883 = true := by decide +kernel
theorem vk0_6 : rowOK (joint) ⟨3, 6, 40⟩ (121/100) (2) k0_5.Xb k0_6 = true :=
  rowOK_of_tree (Q1 := 587885795) (Q2 := 715827883) (.n (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 651856839) (by decide +kernel) wk0_6_1 wk0_6_2)
def k0 : Block := ⟨121/100, 2, ⟨3, 6, 40⟩, joint, [k0_0, k0_1, k0_2, k0_3, k0_4, k0_5, k0_6]⟩
theorem ok_k0 : k0.ok = true :=
  block_ok (by decide +kernel) (rows_cons vk0_0 (rows_cons vk0_1 (rows_cons vk0_2 (rows_cons vk0_3 (rows_cons vk0_4 (rows_cons vk0_5 (rows_cons vk0_6 ((rows_end (by decide +kernel))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_k0

import FPL.Rows.High.Check
/-! Activities 25/100 to 33/100, two separate budgets theta <= 7/10, omega <= 7/8 (5.6(a)); region W >= 4, 0 <= V < 40.
Rows (Xb, b, v, J, A, Lambda) found by linear programming (floating point); tested by the kernel.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def s0_0 : Row := ⟨21.4975, 0.00663138, 83.5333, 95.6522, 0.149866, 0.45298⟩
def s0_1 : Row := ⟨26.2891, 0.0123011, 128.085, 125.725, 0.0902508, 0.467185⟩
def s0_2 : Row := ⟨33.0304, 0.0116161, 214.701, 325.203, 0.0880287, 0.491885⟩
def s0_3 : Row := ⟨43.1025, 0.0101189, 424.237, 842.437, 0.0418154, 0.259023⟩
def s0_4 : Row := ⟨58.7344, 0.00961317, 870.741, 5825.26, 0.0522329, 0.302166⟩
def s0_5 : Row := ⟨82.2304, 0.00894378, 1965.76, 72448.8, 0.0736109, 0.28283⟩
def s0_6 : Row := ⟨118.516, 0.0063607, 4658.54, 9871933, 0.0951999, 0.272406⟩
def s0_7 : Row := ⟨173.728, 0.00480317, 12007.4, 7202131288, 0.130438, 0.187491⟩
def s0_8 : Row := ⟨250.001, 0.0029179, 26870, 1471546213771110, 0.136178, 0.260662⟩
theorem ws0_0_1 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_0 0 (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 214748364 227665559 = true := by decide +kernel
theorem ws0_0_2 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 227665559 240582754 = true := by decide +kernel
theorem ws0_0_3 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_0 0 (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 240582754 253499949 = true := by decide +kernel
theorem ws0_0_4 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_0 0 (.n (.n .l .l) (.n .l .l)) 253499949 259958547 = true := by decide +kernel
theorem ws0_0_5 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_0 0 (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))) 259958547 266417145 = true := by decide +kernel
theorem vs0_0 : rowOK (sep (7/10) (7/8)) ⟨4, 0, 40⟩ (25/100) (33/100) 0 s0_0 = true :=
  rowOK_of_tree (Q1 := 214748364) (Q2 := 266417145) (.n (.n (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 240582754) (by decide +kernel) (partsT_node (m := 227665559) (by decide +kernel) ws0_0_1 ws0_0_2) (partsT_node (m := 253499949) (by decide +kernel) ws0_0_3 (partsT_node (m := 259958547) (by decide +kernel) ws0_0_4 ws0_0_5)))
theorem ws0_1_1 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_1 s0_0.Xb (.n (.n (.n .l .l) .l) (.n .l .l)) 214748364 221206961 = true := by decide +kernel
theorem ws0_1_2 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_1 s0_0.Xb (.n (.n .l .l) (.n .l .l)) 221206961 227665559 = true := by decide +kernel
theorem ws0_1_3 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_1 s0_0.Xb (.n (.n .l .l) (.n .l .l)) 227665559 240582754 = true := by decide +kernel
theorem ws0_1_4 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_1 s0_0.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 240582754 253499949 = true := by decide +kernel
theorem ws0_1_5 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_1 s0_0.Xb (.n .l (.n .l .l)) 253499949 259958547 = true := by decide +kernel
theorem ws0_1_6 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_1 s0_0.Xb (.n (.n .l .l) (.n .l (.n .l .l))) 259958547 263187846 = true := by decide +kernel
theorem ws0_1_7 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_1 s0_0.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 263187846 266417145 = true := by decide +kernel
theorem vs0_1 : rowOK (sep (7/10) (7/8)) ⟨4, 0, 40⟩ (25/100) (33/100) s0_0.Xb s0_1 = true :=
  rowOK_of_tree (Q1 := 214748364) (Q2 := 266417145) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) (.n (.n .l (.n .l .l)) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 240582754) (by decide +kernel) (partsT_node (m := 227665559) (by decide +kernel) (partsT_node (m := 221206961) (by decide +kernel) ws0_1_1 ws0_1_2) ws0_1_3) (partsT_node (m := 253499949) (by decide +kernel) ws0_1_4 (partsT_node (m := 259958547) (by decide +kernel) ws0_1_5 (partsT_node (m := 263187846) (by decide +kernel) ws0_1_6 ws0_1_7))))
theorem ws0_2_1 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_2 s0_1.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 214748364 221206961 = true := by decide +kernel
theorem ws0_2_2 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_2 s0_1.Xb (.n (.n .l .l) (.n .l .l)) 221206961 227665559 = true := by decide +kernel
theorem ws0_2_3 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_2 s0_1.Xb (.n (.n .l .l) (.n .l .l)) 227665559 240582754 = true := by decide +kernel
theorem ws0_2_4 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_2 s0_1.Xb (.n (.n (.n .l .l) .l) (.n (.n .l .l) (.n .l .l))) 240582754 253499949 = true := by decide +kernel
theorem ws0_2_5 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_2 s0_1.Xb (.n (.n .l .l) (.n .l .l)) 253499949 259958547 = true := by decide +kernel
theorem ws0_2_6 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_2 s0_1.Xb (.n (.n .l .l) (.n .l .l)) 259958547 263187846 = true := by decide +kernel
theorem ws0_2_7 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_2 s0_1.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) 263187846 266417145 = true := by decide +kernel
theorem vs0_2 : rowOK (sep (7/10) (7/8)) ⟨4, 0, 40⟩ (25/100) (33/100) s0_1.Xb s0_2 = true :=
  rowOK_of_tree (Q1 := 214748364) (Q2 := 266417145) (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n (.n .l .l) .l) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 240582754) (by decide +kernel) (partsT_node (m := 227665559) (by decide +kernel) (partsT_node (m := 221206961) (by decide +kernel) ws0_2_1 ws0_2_2) ws0_2_3) (partsT_node (m := 253499949) (by decide +kernel) ws0_2_4 (partsT_node (m := 259958547) (by decide +kernel) ws0_2_5 (partsT_node (m := 263187846) (by decide +kernel) ws0_2_6 ws0_2_7))))
theorem ws0_3_1 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_3 s0_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) 214748364 221206961 = true := by decide +kernel
theorem ws0_3_2 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_3 s0_2.Xb (.n (.n .l .l) (.n .l .l)) 221206961 227665559 = true := by decide +kernel
theorem ws0_3_3 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_3 s0_2.Xb (.n (.n (.n .l .l) .l) (.n (.n .l .l) (.n .l .l))) 227665559 240582754 = true := by decide +kernel
theorem ws0_3_4 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_3 s0_2.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 240582754 253499949 = true := by decide +kernel
theorem ws0_3_5 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_3 s0_2.Xb (.n (.n .l .l) (.n (.n .l .l) .l)) 253499949 259958547 = true := by decide +kernel
theorem ws0_3_6 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_3 s0_2.Xb (.n .l .l) 259958547 263187846 = true := by decide +kernel
theorem ws0_3_7 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_3 s0_2.Xb (.n .l (.n .l .l)) 263187846 264802495 = true := by decide +kernel
theorem ws0_3_8 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_3 s0_2.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 264802495 266417145 = true := by decide +kernel
theorem vs0_3 : rowOK (sep (7/10) (7/8)) ⟨4, 0, 40⟩ (25/100) (33/100) s0_2.Xb s0_3 = true :=
  rowOK_of_tree (Q1 := 214748364) (Q2 := 266417145) (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) .l) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 240582754) (by decide +kernel) (partsT_node (m := 227665559) (by decide +kernel) (partsT_node (m := 221206961) (by decide +kernel) ws0_3_1 ws0_3_2) ws0_3_3) (partsT_node (m := 253499949) (by decide +kernel) ws0_3_4 (partsT_node (m := 259958547) (by decide +kernel) ws0_3_5 (partsT_node (m := 263187846) (by decide +kernel) ws0_3_6 (partsT_node (m := 264802495) (by decide +kernel) ws0_3_7 ws0_3_8)))))
theorem ws0_4_1 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_4 s0_3.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 214748364 221206961 = true := by decide +kernel
theorem ws0_4_2 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_4 s0_3.Xb (.n (.n .l .l) (.n .l .l)) 221206961 227665559 = true := by decide +kernel
theorem ws0_4_3 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_4 s0_3.Xb (.n (.n .l .l) (.n .l .l)) 227665559 240582754 = true := by decide +kernel
theorem ws0_4_4 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_4 s0_3.Xb (.n (.n .l .l) (.n .l .l)) 240582754 253499949 = true := by decide +kernel
theorem ws0_4_5 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_4 s0_3.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))) 253499949 266417145 = true := by decide +kernel
theorem vs0_4 : rowOK (sep (7/10) (7/8)) ⟨4, 0, 40⟩ (25/100) (33/100) s0_3.Xb s0_4 = true :=
  rowOK_of_tree (Q1 := 214748364) (Q2 := 266417145) (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 240582754) (by decide +kernel) (partsT_node (m := 227665559) (by decide +kernel) (partsT_node (m := 221206961) (by decide +kernel) ws0_4_1 ws0_4_2) ws0_4_3) (partsT_node (m := 253499949) (by decide +kernel) ws0_4_4 ws0_4_5))
theorem ws0_5_1 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_5 s0_4.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 214748364 221206961 = true := by decide +kernel
theorem ws0_5_2 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_5 s0_4.Xb (.n (.n .l .l) .l) 221206961 227665559 = true := by decide +kernel
theorem ws0_5_3 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_5 s0_4.Xb (.n (.n .l .l) (.n .l .l)) 227665559 240582754 = true := by decide +kernel
theorem ws0_5_4 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_5 s0_4.Xb (.n (.n .l .l) (.n .l .l)) 240582754 253499949 = true := by decide +kernel
theorem ws0_5_5 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_5 s0_4.Xb (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) 253499949 266417145 = true := by decide +kernel
theorem vs0_5 : rowOK (sep (7/10) (7/8)) ⟨4, 0, 40⟩ (25/100) (33/100) s0_4.Xb s0_5 = true :=
  rowOK_of_tree (Q1 := 214748364) (Q2 := 266417145) (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 240582754) (by decide +kernel) (partsT_node (m := 227665559) (by decide +kernel) (partsT_node (m := 221206961) (by decide +kernel) ws0_5_1 ws0_5_2) ws0_5_3) (partsT_node (m := 253499949) (by decide +kernel) ws0_5_4 ws0_5_5))
theorem ws0_6_1 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_6 s0_5.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 214748364 221206961 = true := by decide +kernel
theorem ws0_6_2 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_6 s0_5.Xb (.n (.n .l .l) .l) 221206961 227665559 = true := by decide +kernel
theorem ws0_6_3 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_6 s0_5.Xb (.n (.n .l .l) (.n .l .l)) 227665559 240582754 = true := by decide +kernel
theorem ws0_6_4 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_6 s0_5.Xb (.n (.n .l .l) (.n .l .l)) 240582754 253499949 = true := by decide +kernel
theorem ws0_6_5 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_6 s0_5.Xb (.n (.n .l .l) (.n .l .l)) 253499949 259958547 = true := by decide +kernel
theorem ws0_6_6 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_6 s0_5.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))) 259958547 266417145 = true := by decide +kernel
theorem vs0_6 : rowOK (sep (7/10) (7/8)) ⟨4, 0, 40⟩ (25/100) (33/100) s0_5.Xb s0_6 = true :=
  rowOK_of_tree (Q1 := 214748364) (Q2 := 266417145) (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 240582754) (by decide +kernel) (partsT_node (m := 227665559) (by decide +kernel) (partsT_node (m := 221206961) (by decide +kernel) ws0_6_1 ws0_6_2) ws0_6_3) (partsT_node (m := 253499949) (by decide +kernel) ws0_6_4 (partsT_node (m := 259958547) (by decide +kernel) ws0_6_5 ws0_6_6)))
theorem ws0_7_1 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_7 s0_6.Xb (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) 214748364 221206961 = true := by decide +kernel
theorem ws0_7_2 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_7 s0_6.Xb (.n (.n .l .l) (.n .l .l)) 221206961 227665559 = true := by decide +kernel
theorem ws0_7_3 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_7 s0_6.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 227665559 240582754 = true := by decide +kernel
theorem ws0_7_4 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_7 s0_6.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 240582754 253499949 = true := by decide +kernel
theorem ws0_7_5 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_7 s0_6.Xb (.n (.n .l .l) (.n .l .l)) 253499949 259958547 = true := by decide +kernel
theorem ws0_7_6 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_7 s0_6.Xb (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))) 259958547 266417145 = true := by decide +kernel
theorem vs0_7 : rowOK (sep (7/10) (7/8)) ⟨4, 0, 40⟩ (25/100) (33/100) s0_6.Xb s0_7 = true :=
  rowOK_of_tree (Q1 := 214748364) (Q2 := 266417145) (.n (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 240582754) (by decide +kernel) (partsT_node (m := 227665559) (by decide +kernel) (partsT_node (m := 221206961) (by decide +kernel) ws0_7_1 ws0_7_2) ws0_7_3) (partsT_node (m := 253499949) (by decide +kernel) ws0_7_4 (partsT_node (m := 259958547) (by decide +kernel) ws0_7_5 ws0_7_6)))
theorem ws0_8_1 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_8 s0_7.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) 214748364 227665559 = true := by decide +kernel
theorem ws0_8_2 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_8 s0_7.Xb (.n (.n .l .l) (.n .l .l)) 227665559 240582754 = true := by decide +kernel
theorem ws0_8_3a : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_8 s0_7.Xb (.n (.n .l .l) (.n .l .l)) 240582754 253499949 = true := by decide +kernel
theorem ws0_8_3b : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_8 s0_7.Xb (.n (.n .l .l) (.n .l .l)) 253499949 266417145 = true := by decide +kernel
theorem ws0_8_3 : partsT (sep (7/10) (7/8)) ⟨4, 0, 40⟩ s0_8 s0_7.Xb (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) 240582754 266417145 = true := partsT_node (by norm_num) ws0_8_3a ws0_8_3b
theorem vs0_8 : rowOK (sep (7/10) (7/8)) ⟨4, 0, 40⟩ (25/100) (33/100) s0_7.Xb s0_8 = true :=
  rowOK_of_tree (Q1 := 214748364) (Q2 := 266417145) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 240582754) (by decide +kernel) (partsT_node (m := 227665559) (by decide +kernel) ws0_8_1 ws0_8_2) ws0_8_3)
def s0 : Block := ⟨25/100, 33/100, ⟨4, 0, 40⟩, sep (7/10) (7/8), [s0_0, s0_1, s0_2, s0_3, s0_4, s0_5, s0_6, s0_7, s0_8]⟩
theorem ok_s0 : s0.ok = true :=
  block_ok (by decide +kernel) (rows_cons vs0_0 (rows_cons vs0_1 (rows_cons vs0_2 (rows_cons vs0_3 (rows_cons vs0_4 (rows_cons vs0_5 (rows_cons vs0_6 (rows_cons vs0_7 (rows_cons vs0_8 ((rows_end (by decide +kernel))))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_s0

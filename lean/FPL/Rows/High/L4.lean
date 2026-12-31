import FPL.Rows.High.Check
/-! Low activities: separate budgets, using the same checker as the high rows.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def l4_0 : Row := ⟨48.73572888, 0.004864860614, 425.4605353, 1405.844684, 0.02413898623, 0.4898028704⟩
def l4_1 : Row := ⟨54.95203375, 0.004573681712, 551.730312, 3326.799706, 0.02072121366, 0.5329092019⟩
def l4_2 : Row := ⟨63.66057848, 0.008248904446, 817.3837257, 4966.363634, 0.000438058376, 0.483604924⟩
def l4_3 : Row := ⟨75.77185114, 0.006718614833, 1246.972454, 14710.94022, (-0.03375833636), 0.4604150414⟩
def l4_4 : Row := ⟨92.93556615, 0.006461651303, 1943.982629, 106647.5339, (-0.008581481471), 0.5272748082⟩
def l4_5 : Row := ⟨116.7890443, 0.006241198867, 3401.55735, 1014044.472, 0.02415569871, 0.4896644331⟩
def l4_6 : Row := ⟨150.4589538, 0.005151128932, 6073.888182, 29517740.54, 0.04789331875, 0.547950198⟩
def l4_7 : Row := ⟨197.1740776, 0.003580243812, 11450.76229, 6142959724.0, 0.04276626669, 0.5601793772⟩
def l4_8 : Row := ⟨263.3454122, 0.00309313455, 23147.43936, 3660760120000.0, 0.08040143741, 0.6057605102⟩
def l4_9 : Row := ⟨298.1266139, 0.002330525484, 34877.51513, 1368516431000000000, 0.006993091115, 0.5795750519⟩
theorem wl4_0_1 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_0 0 (.n (.n .l .l) (.n .l .l)) 171437770 176984721 = true := by decide +kernel
theorem wl4_0_2 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_0 0 (.n (.n .l .l) (.n .l .l)) 176984721 179758196 = true := by decide +kernel
theorem wl4_0_3 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_0 0 (.n .l (.n .l .l)) 179758196 182531672 = true := by decide +kernel
theorem wl4_0_4 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_0 0 (.n (.n .l .l) (.n .l .l)) 182531672 185305147 = true := by decide +kernel
theorem wl4_0_5 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_0 0 (.n (.n .l .l) (.n .l .l)) 185305147 188078623 = true := by decide +kernel
theorem wl4_0_6 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_0 0 (.n (.n .l .l) (.n .l .l)) 188078623 190852099 = true := by decide +kernel
theorem wl4_0_7 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_0 0 (.n .l (.n .l .l)) 190852099 192238837 = true := by decide +kernel
theorem wl4_0_8 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_0 0 (.n .l .l) 192238837 192932206 = true := by decide +kernel
theorem wl4_0_9 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_0 0 (.n (.n .l .l) (.n .l .l)) 192932206 193625575 = true := by decide +kernel
theorem vl4_0 : rowOK (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ (19/100) (11/50) 0 l4_0 = true :=
  rowOK_of_tree (Q1 := 171437770) (Q2 := 193625575) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n .l (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 182531672) (by decide +kernel) (partsT_node (m := 176984721) (by decide +kernel) wl4_0_1 (partsT_node (m := 179758196) (by decide +kernel) wl4_0_2 wl4_0_3)) (partsT_node (m := 188078623) (by decide +kernel) (partsT_node (m := 185305147) (by decide +kernel) wl4_0_4 wl4_0_5) (partsT_node (m := 190852099) (by decide +kernel) wl4_0_6 (partsT_node (m := 192238837) (by decide +kernel) wl4_0_7 (partsT_node (m := 192932206) (by decide +kernel) wl4_0_8 wl4_0_9)))))
theorem wl4_1_1 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_1 l4_0.Xb (.n (.n .l .l) (.n .l .l)) 171437770 174211245 = true := by decide +kernel
theorem wl4_1_2 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_1 l4_0.Xb (.n .l .l) 174211245 176984721 = true := by decide +kernel
theorem wl4_1_3 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_1 l4_0.Xb (.n (.n .l .l) (.n .l .l)) 176984721 182531672 = true := by decide +kernel
theorem wl4_1_4 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_1 l4_0.Xb (.n .l (.n .l .l)) 182531672 185305147 = true := by decide +kernel
theorem wl4_1_5 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_1 l4_0.Xb (.n (.n .l .l) (.n .l .l)) 185305147 188078623 = true := by decide +kernel
theorem wl4_1_6 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_1 l4_0.Xb (.n .l .l) 188078623 189465361 = true := by decide +kernel
theorem wl4_1_7 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_1 l4_0.Xb (.n .l (.n .l .l)) 189465361 190852099 = true := by decide +kernel
theorem wl4_1_8 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_1 l4_0.Xb (.n (.n .l .l) (.n .l .l)) 190852099 192238837 = true := by decide +kernel
theorem wl4_1_9 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_1 l4_0.Xb (.n (.n .l .l) (.n .l .l)) 192238837 193625575 = true := by decide +kernel
theorem vl4_1 : rowOK (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ (19/100) (11/50) l4_0.Xb l4_1 = true :=
  rowOK_of_tree (Q1 := 171437770) (Q2 := 193625575) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 182531672) (by decide +kernel) (partsT_node (m := 176984721) (by decide +kernel) (partsT_node (m := 174211245) (by decide +kernel) wl4_1_1 wl4_1_2) wl4_1_3) (partsT_node (m := 188078623) (by decide +kernel) (partsT_node (m := 185305147) (by decide +kernel) wl4_1_4 wl4_1_5) (partsT_node (m := 190852099) (by decide +kernel) (partsT_node (m := 189465361) (by decide +kernel) wl4_1_6 wl4_1_7) (partsT_node (m := 192238837) (by decide +kernel) wl4_1_8 wl4_1_9))))
theorem wl4_2_1 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_2 l4_1.Xb (.n (.n .l .l) (.n .l .l)) 171437770 174211245 = true := by decide +kernel
theorem wl4_2_2 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_2 l4_1.Xb (.n .l .l) 174211245 176984721 = true := by decide +kernel
theorem wl4_2_3 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_2 l4_1.Xb (.n (.n .l .l) (.n .l .l)) 176984721 182531672 = true := by decide +kernel
theorem wl4_2_4 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_2 l4_1.Xb (.n (.n .l .l) (.n .l .l)) 182531672 188078623 = true := by decide +kernel
theorem wl4_2_5 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_2 l4_1.Xb (.n .l (.n .l .l)) 188078623 190852099 = true := by decide +kernel
theorem wl4_2_6 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_2 l4_1.Xb (.n .l .l) 190852099 192238837 = true := by decide +kernel
theorem wl4_2_7 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_2 l4_1.Xb (.n .l (.n .l .l)) 192238837 193625575 = true := by decide +kernel
theorem vl4_2 : rowOK (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ (19/100) (11/50) l4_1.Xb l4_2 = true :=
  rowOK_of_tree (Q1 := 171437770) (Q2 := 193625575) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 182531672) (by decide +kernel) (partsT_node (m := 176984721) (by decide +kernel) (partsT_node (m := 174211245) (by decide +kernel) wl4_2_1 wl4_2_2) wl4_2_3) (partsT_node (m := 188078623) (by decide +kernel) wl4_2_4 (partsT_node (m := 190852099) (by decide +kernel) wl4_2_5 (partsT_node (m := 192238837) (by decide +kernel) wl4_2_6 wl4_2_7))))
theorem wl4_3_1 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_3 l4_2.Xb (.n (.n .l .l) .l) 171437770 172824507 = true := by decide +kernel
theorem wl4_3_2 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_3 l4_2.Xb (.n .l .l) 172824507 174211245 = true := by decide +kernel
theorem wl4_3_3 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_3 l4_2.Xb (.n (.n .l .l) .l) 174211245 176984721 = true := by decide +kernel
theorem wl4_3_4 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_3 l4_2.Xb (.n (.n .l .l) (.n .l .l)) 176984721 182531672 = true := by decide +kernel
theorem wl4_3_5 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_3 l4_2.Xb (.n (.n .l .l) (.n .l .l)) 182531672 188078623 = true := by decide +kernel
theorem wl4_3_6 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_3 l4_2.Xb (.n .l (.n .l .l)) 188078623 190852099 = true := by decide +kernel
theorem wl4_3_7 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_3 l4_2.Xb (.n .l .l) 190852099 192238837 = true := by decide +kernel
theorem wl4_3_8 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_3 l4_2.Xb (.n .l (.n .l .l)) 192238837 193625575 = true := by decide +kernel
theorem vl4_3 : rowOK (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ (19/100) (11/50) l4_2.Xb l4_3 = true :=
  rowOK_of_tree (Q1 := 171437770) (Q2 := 193625575) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 182531672) (by decide +kernel) (partsT_node (m := 176984721) (by decide +kernel) (partsT_node (m := 174211245) (by decide +kernel) (partsT_node (m := 172824507) (by decide +kernel) wl4_3_1 wl4_3_2) wl4_3_3) wl4_3_4) (partsT_node (m := 188078623) (by decide +kernel) wl4_3_5 (partsT_node (m := 190852099) (by decide +kernel) wl4_3_6 (partsT_node (m := 192238837) (by decide +kernel) wl4_3_7 wl4_3_8))))
theorem wl4_4_1 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_4 l4_3.Xb (.n (.n .l .l) (.n .l .l)) 171437770 174211245 = true := by decide +kernel
theorem wl4_4_2 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_4 l4_3.Xb (.n .l .l) 174211245 176984721 = true := by decide +kernel
theorem wl4_4_3 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_4 l4_3.Xb (.n (.n .l .l) (.n .l .l)) 176984721 182531672 = true := by decide +kernel
theorem wl4_4_4 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_4 l4_3.Xb (.n (.n .l .l) (.n .l .l)) 182531672 188078623 = true := by decide +kernel
theorem wl4_4_5 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_4 l4_3.Xb (.n .l .l) 188078623 190852099 = true := by decide +kernel
theorem wl4_4_6 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_4 l4_3.Xb (.n .l .l) 190852099 192238837 = true := by decide +kernel
theorem wl4_4_7 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_4 l4_3.Xb (.n .l (.n .l .l)) 192238837 193625575 = true := by decide +kernel
theorem vl4_4 : rowOK (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ (19/100) (11/50) l4_3.Xb l4_4 = true :=
  rowOK_of_tree (Q1 := 171437770) (Q2 := 193625575) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 182531672) (by decide +kernel) (partsT_node (m := 176984721) (by decide +kernel) (partsT_node (m := 174211245) (by decide +kernel) wl4_4_1 wl4_4_2) wl4_4_3) (partsT_node (m := 188078623) (by decide +kernel) wl4_4_4 (partsT_node (m := 190852099) (by decide +kernel) wl4_4_5 (partsT_node (m := 192238837) (by decide +kernel) wl4_4_6 wl4_4_7))))
theorem wl4_5_1 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_5 l4_4.Xb (.n (.n .l .l) .l) 171437770 172824507 = true := by decide +kernel
theorem wl4_5_2 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_5 l4_4.Xb (.n .l .l) 172824507 174211245 = true := by decide +kernel
theorem wl4_5_3 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_5 l4_4.Xb (.n .l .l) 174211245 176984721 = true := by decide +kernel
theorem wl4_5_4 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_5 l4_4.Xb (.n (.n .l .l) (.n .l .l)) 176984721 182531672 = true := by decide +kernel
theorem wl4_5_5 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_5 l4_4.Xb (.n (.n .l .l) (.n .l .l)) 182531672 188078623 = true := by decide +kernel
theorem wl4_5_6 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_5 l4_4.Xb (.n .l (.n .l .l)) 188078623 190852099 = true := by decide +kernel
theorem wl4_5_7 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_5 l4_4.Xb (.n .l .l) 190852099 192238837 = true := by decide +kernel
theorem wl4_5_8 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_5 l4_4.Xb (.n .l (.n .l .l)) 192238837 193625575 = true := by decide +kernel
theorem vl4_5 : rowOK (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ (19/100) (11/50) l4_4.Xb l4_5 = true :=
  rowOK_of_tree (Q1 := 171437770) (Q2 := 193625575) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 182531672) (by decide +kernel) (partsT_node (m := 176984721) (by decide +kernel) (partsT_node (m := 174211245) (by decide +kernel) (partsT_node (m := 172824507) (by decide +kernel) wl4_5_1 wl4_5_2) wl4_5_3) wl4_5_4) (partsT_node (m := 188078623) (by decide +kernel) wl4_5_5 (partsT_node (m := 190852099) (by decide +kernel) wl4_5_6 (partsT_node (m := 192238837) (by decide +kernel) wl4_5_7 wl4_5_8))))
theorem wl4_6_1 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_6 l4_5.Xb (.n (.n .l .l) .l) 171437770 172824507 = true := by decide +kernel
theorem wl4_6_2 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_6 l4_5.Xb (.n .l .l) 172824507 174211245 = true := by decide +kernel
theorem wl4_6_3 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_6 l4_5.Xb (.n .l .l) 174211245 176984721 = true := by decide +kernel
theorem wl4_6_4 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_6 l4_5.Xb (.n (.n .l .l) (.n .l .l)) 176984721 182531672 = true := by decide +kernel
theorem wl4_6_5 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_6 l4_5.Xb (.n (.n .l .l) (.n .l .l)) 182531672 188078623 = true := by decide +kernel
theorem wl4_6_6 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_6 l4_5.Xb (.n .l (.n .l .l)) 188078623 190852099 = true := by decide +kernel
theorem wl4_6_7 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_6 l4_5.Xb (.n .l .l) 190852099 192238837 = true := by decide +kernel
theorem wl4_6_8 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_6 l4_5.Xb (.n .l .l) 192238837 192932206 = true := by decide +kernel
theorem wl4_6_9 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_6 l4_5.Xb (.n .l (.n .l .l)) 192932206 193625575 = true := by decide +kernel
theorem vl4_6 : rowOK (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ (19/100) (11/50) l4_5.Xb l4_6 = true :=
  rowOK_of_tree (Q1 := 171437770) (Q2 := 193625575) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 182531672) (by decide +kernel) (partsT_node (m := 176984721) (by decide +kernel) (partsT_node (m := 174211245) (by decide +kernel) (partsT_node (m := 172824507) (by decide +kernel) wl4_6_1 wl4_6_2) wl4_6_3) wl4_6_4) (partsT_node (m := 188078623) (by decide +kernel) wl4_6_5 (partsT_node (m := 190852099) (by decide +kernel) wl4_6_6 (partsT_node (m := 192238837) (by decide +kernel) wl4_6_7 (partsT_node (m := 192932206) (by decide +kernel) wl4_6_8 wl4_6_9)))))
theorem wl4_7_1 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_7 l4_6.Xb (.n (.n .l .l) .l) 171437770 172824507 = true := by decide +kernel
theorem wl4_7_2 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_7 l4_6.Xb (.n .l .l) 172824507 174211245 = true := by decide +kernel
theorem wl4_7_3 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_7 l4_6.Xb (.n .l .l) 174211245 176984721 = true := by decide +kernel
theorem wl4_7_4 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_7 l4_6.Xb (.n (.n .l .l) (.n .l .l)) 176984721 182531672 = true := by decide +kernel
theorem wl4_7_5 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_7 l4_6.Xb (.n (.n .l .l) (.n .l .l)) 182531672 188078623 = true := by decide +kernel
theorem wl4_7_6 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_7 l4_6.Xb (.n .l (.n .l .l)) 188078623 190852099 = true := by decide +kernel
theorem wl4_7_7 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_7 l4_6.Xb (.n .l .l) 190852099 192238837 = true := by decide +kernel
theorem wl4_7_8 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_7 l4_6.Xb (.n .l (.n .l .l)) 192238837 193625575 = true := by decide +kernel
theorem vl4_7 : rowOK (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ (19/100) (11/50) l4_6.Xb l4_7 = true :=
  rowOK_of_tree (Q1 := 171437770) (Q2 := 193625575) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 182531672) (by decide +kernel) (partsT_node (m := 176984721) (by decide +kernel) (partsT_node (m := 174211245) (by decide +kernel) (partsT_node (m := 172824507) (by decide +kernel) wl4_7_1 wl4_7_2) wl4_7_3) wl4_7_4) (partsT_node (m := 188078623) (by decide +kernel) wl4_7_5 (partsT_node (m := 190852099) (by decide +kernel) wl4_7_6 (partsT_node (m := 192238837) (by decide +kernel) wl4_7_7 wl4_7_8))))
theorem wl4_8_1 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_8 l4_7.Xb (.n (.n (.n .l .l) .l) .l) 171437770 172824507 = true := by decide +kernel
theorem wl4_8_2 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_8 l4_7.Xb (.n .l .l) 172824507 174211245 = true := by decide +kernel
theorem wl4_8_3 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_8 l4_7.Xb (.n .l .l) 174211245 176984721 = true := by decide +kernel
theorem wl4_8_4 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_8 l4_7.Xb (.n (.n .l .l) (.n .l .l)) 176984721 182531672 = true := by decide +kernel
theorem wl4_8_5 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_8 l4_7.Xb (.n .l .l) 182531672 185305147 = true := by decide +kernel
theorem wl4_8_6 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_8 l4_7.Xb (.n .l (.n .l .l)) 185305147 188078623 = true := by decide +kernel
theorem wl4_8_7 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_8 l4_7.Xb (.n (.n .l .l) (.n .l .l)) 188078623 190852099 = true := by decide +kernel
theorem wl4_8_8 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_8 l4_7.Xb (.n .l .l) 190852099 192238837 = true := by decide +kernel
theorem wl4_8_9 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_8 l4_7.Xb (.n .l .l) 192238837 192932206 = true := by decide +kernel
theorem wl4_8_10 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_8 l4_7.Xb (.n .l (.n .l .l)) 192932206 193625575 = true := by decide +kernel
theorem vl4_8 : rowOK (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ (19/100) (11/50) l4_7.Xb l4_8 = true :=
  rowOK_of_tree (Q1 := 171437770) (Q2 := 193625575) (.n (.n (.n (.n (.n (.n (.n .l .l) .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 182531672) (by decide +kernel) (partsT_node (m := 176984721) (by decide +kernel) (partsT_node (m := 174211245) (by decide +kernel) (partsT_node (m := 172824507) (by decide +kernel) wl4_8_1 wl4_8_2) wl4_8_3) wl4_8_4) (partsT_node (m := 188078623) (by decide +kernel) (partsT_node (m := 185305147) (by decide +kernel) wl4_8_5 wl4_8_6) (partsT_node (m := 190852099) (by decide +kernel) wl4_8_7 (partsT_node (m := 192238837) (by decide +kernel) wl4_8_8 (partsT_node (m := 192932206) (by decide +kernel) wl4_8_9 wl4_8_10)))))
theorem wl4_9_1 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_9 l4_8.Xb (.n (.n .l .l) (.n .l .l)) 171437770 182531672 = true := by decide +kernel
theorem wl4_9_2 : partsT (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ l4_9 l4_8.Xb (.n (.n .l .l) (.n .l .l)) 182531672 193625575 = true := by decide +kernel
theorem vl4_9 : rowOK (sep (82007/100000) (1)) ⟨35739/5000, 0, 40⟩ (19/100) (11/50) l4_8.Xb l4_9 = true :=
  rowOK_of_tree (Q1 := 171437770) (Q2 := 193625575) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 182531672) (by decide +kernel) wl4_9_1 wl4_9_2)
def l4 : Block := ⟨19/100, 11/50, ⟨35739/5000, 0, 40⟩, sep (82007/100000) (1), [l4_0, l4_1, l4_2, l4_3, l4_4, l4_5, l4_6, l4_7, l4_8, l4_9]⟩
theorem ok_l4 : l4.ok = true :=
  block_ok (by decide +kernel) (rows_cons vl4_0 (rows_cons vl4_1 (rows_cons vl4_2 (rows_cons vl4_3 (rows_cons vl4_4 (rows_cons vl4_5 (rows_cons vl4_6 (rows_cons vl4_7 (rows_cons vl4_8 (rows_cons vl4_9 ((rows_end (by decide +kernel)))))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_l4

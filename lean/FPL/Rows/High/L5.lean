import FPL.Rows.High.Check
/-! Low activities: separate budgets, using the same checker as the high rows.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def l5_0 : Row := ⟨37.99987608, 0.003276193038, 261.9545776, 500.261071, 0.03698419593, 0.4277336477⟩
def l5_1 : Row := ⟨45.96950218, 0.006267212514, 382.6342888, 1170.456769, 0.0350574926, 0.5440597965⟩
def l5_2 : Row := ⟨57.7574658, 0.005771503947, 669.4325879, 4596.864227, 0.0244427716, 0.4587849834⟩
def l5_3 : Row := ⟨74.96301854, 0.007264368203, 1242.31158, 16846.75028, 0.01188764683, 0.4832951925⟩
def l5_4 : Row := ⟨100.848586, 0.005869370249, 2429.567543, 428884.8859, 0.03506818153, 0.5518694637⟩
def l5_5 : Row := ⟨138.9798089, 0.004820556774, 5360.698507, 21976961.6, 0.05838893688, 0.5011049448⟩
def l5_6 : Row := ⟨196.0589979, 0.003283471547, 12211.6008, 35985672620.0, 0.06303105145, 0.4846497075⟩
def l5_7 : Row := ⟨270.6184524, 0.002215467102, 26441.88816, 1500028473000000.0, 0.05820264878, 0.5151093834⟩
theorem wl5_0_1 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_0 0 (.n .l (.n .l .l)) 193625574 196297992 = true := by decide +kernel
theorem wl5_0_2 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_0 0 (.n (.n .l .l) (.n .l .l)) 196297992 198970410 = true := by decide +kernel
theorem wl5_0_3 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_0 0 (.n (.n .l .l) (.n .l .l)) 198970410 201642828 = true := by decide +kernel
theorem wl5_0_4 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_0 0 (.n .l (.n .l .l)) 201642828 202979037 = true := by decide +kernel
theorem wl5_0_5 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_0 0 (.n .l .l) 202979037 203647141 = true := by decide +kernel
theorem wl5_0_6 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_0 0 (.n (.n .l .l) (.n .l .l)) 203647141 204315246 = true := by decide +kernel
theorem vl5_0 : rowOK (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ (11/50) (47/200) 0 l5_0 = true :=
  rowOK_of_tree (Q1 := 193625574) (Q2 := 204315246) (.n (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 198970410) (by decide +kernel) (partsT_node (m := 196297992) (by decide +kernel) wl5_0_1 wl5_0_2) (partsT_node (m := 201642828) (by decide +kernel) wl5_0_3 (partsT_node (m := 202979037) (by decide +kernel) wl5_0_4 (partsT_node (m := 203647141) (by decide +kernel) wl5_0_5 wl5_0_6))))
theorem wl5_1_1 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_1 l5_0.Xb (.n (.n .l .l) (.n .l .l)) 193625574 196297992 = true := by decide +kernel
theorem wl5_1_2 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_1 l5_0.Xb (.n (.n .l .l) (.n .l .l)) 196297992 198970410 = true := by decide +kernel
theorem wl5_1_3 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_1 l5_0.Xb (.n (.n .l .l) (.n .l .l)) 198970410 201642828 = true := by decide +kernel
theorem wl5_1_4 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_1 l5_0.Xb (.n (.n .l .l) (.n .l .l)) 201642828 202979037 = true := by decide +kernel
theorem wl5_1_5 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_1 l5_0.Xb (.n .l .l) 202979037 203647141 = true := by decide +kernel
theorem wl5_1_6 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_1 l5_0.Xb (.n .l (.n .l .l)) 203647141 204315246 = true := by decide +kernel
theorem vl5_1 : rowOK (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ (11/50) (47/200) l5_0.Xb l5_1 = true :=
  rowOK_of_tree (Q1 := 193625574) (Q2 := 204315246) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 198970410) (by decide +kernel) (partsT_node (m := 196297992) (by decide +kernel) wl5_1_1 wl5_1_2) (partsT_node (m := 201642828) (by decide +kernel) wl5_1_3 (partsT_node (m := 202979037) (by decide +kernel) wl5_1_4 (partsT_node (m := 203647141) (by decide +kernel) wl5_1_5 wl5_1_6))))
theorem wl5_2_1 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_2 l5_1.Xb (.n (.n .l .l) (.n .l .l)) 193625574 196297992 = true := by decide +kernel
theorem wl5_2_2 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_2 l5_1.Xb (.n (.n .l .l) (.n .l .l)) 196297992 198970410 = true := by decide +kernel
theorem wl5_2_3 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_2 l5_1.Xb (.n .l .l) 198970410 200306619 = true := by decide +kernel
theorem wl5_2_4 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_2 l5_1.Xb (.n (.n .l .l) .l) 200306619 201642828 = true := by decide +kernel
theorem wl5_2_5 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_2 l5_1.Xb (.n .l (.n .l .l)) 201642828 202979037 = true := by decide +kernel
theorem wl5_2_6 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_2 l5_1.Xb (.n .l .l) 202979037 203647141 = true := by decide +kernel
theorem wl5_2_7 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_2 l5_1.Xb (.n (.n .l .l) (.n .l .l)) 203647141 204315246 = true := by decide +kernel
theorem vl5_2 : rowOK (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ (11/50) (47/200) l5_1.Xb l5_2 = true :=
  rowOK_of_tree (Q1 := 193625574) (Q2 := 204315246) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n (.n .l .l) .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 198970410) (by decide +kernel) (partsT_node (m := 196297992) (by decide +kernel) wl5_2_1 wl5_2_2) (partsT_node (m := 201642828) (by decide +kernel) (partsT_node (m := 200306619) (by decide +kernel) wl5_2_3 wl5_2_4) (partsT_node (m := 202979037) (by decide +kernel) wl5_2_5 (partsT_node (m := 203647141) (by decide +kernel) wl5_2_6 wl5_2_7))))
theorem wl5_3_1 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_3 l5_2.Xb (.n (.n .l .l) .l) 193625574 196297992 = true := by decide +kernel
theorem wl5_3_2 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_3 l5_2.Xb (.n .l (.n .l .l)) 196297992 198970410 = true := by decide +kernel
theorem wl5_3_3 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_3 l5_2.Xb (.n (.n .l .l) (.n .l .l)) 198970410 201642828 = true := by decide +kernel
theorem wl5_3_4 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_3 l5_2.Xb (.n (.n .l .l) (.n .l .l)) 201642828 204315246 = true := by decide +kernel
theorem vl5_3 : rowOK (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ (11/50) (47/200) l5_2.Xb l5_3 = true :=
  rowOK_of_tree (Q1 := 193625574) (Q2 := 204315246) (.n (.n (.n (.n .l .l) .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 198970410) (by decide +kernel) (partsT_node (m := 196297992) (by decide +kernel) wl5_3_1 wl5_3_2) (partsT_node (m := 201642828) (by decide +kernel) wl5_3_3 wl5_3_4))
theorem wl5_4_1 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_4 l5_3.Xb (.n (.n .l .l) .l) 193625574 194961783 = true := by decide +kernel
theorem wl5_4_2 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_4 l5_3.Xb (.n .l .l) 194961783 196297992 = true := by decide +kernel
theorem wl5_4_3 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_4 l5_3.Xb (.n .l .l) 196297992 198970410 = true := by decide +kernel
theorem wl5_4_4 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_4 l5_3.Xb (.n .l (.n .l .l)) 198970410 201642828 = true := by decide +kernel
theorem wl5_4_5 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_4 l5_3.Xb (.n .l .l) 201642828 202979037 = true := by decide +kernel
theorem wl5_4_6 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_4 l5_3.Xb (.n .l (.n .l .l)) 202979037 204315246 = true := by decide +kernel
theorem vl5_4 : rowOK (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ (11/50) (47/200) l5_3.Xb l5_4 = true :=
  rowOK_of_tree (Q1 := 193625574) (Q2 := 204315246) (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 198970410) (by decide +kernel) (partsT_node (m := 196297992) (by decide +kernel) (partsT_node (m := 194961783) (by decide +kernel) wl5_4_1 wl5_4_2) wl5_4_3) (partsT_node (m := 201642828) (by decide +kernel) wl5_4_4 (partsT_node (m := 202979037) (by decide +kernel) wl5_4_5 wl5_4_6)))
theorem wl5_5_1 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_5 l5_4.Xb (.n (.n .l .l) .l) 193625574 194961783 = true := by decide +kernel
theorem wl5_5_2 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_5 l5_4.Xb (.n .l .l) 194961783 196297992 = true := by decide +kernel
theorem wl5_5_3 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_5 l5_4.Xb (.n .l .l) 196297992 198970410 = true := by decide +kernel
theorem wl5_5_4 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_5 l5_4.Xb (.n .l (.n .l .l)) 198970410 201642828 = true := by decide +kernel
theorem wl5_5_5 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_5 l5_4.Xb (.n .l .l) 201642828 202979037 = true := by decide +kernel
theorem wl5_5_6 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_5 l5_4.Xb (.n .l (.n .l .l)) 202979037 204315246 = true := by decide +kernel
theorem vl5_5 : rowOK (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ (11/50) (47/200) l5_4.Xb l5_5 = true :=
  rowOK_of_tree (Q1 := 193625574) (Q2 := 204315246) (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 198970410) (by decide +kernel) (partsT_node (m := 196297992) (by decide +kernel) (partsT_node (m := 194961783) (by decide +kernel) wl5_5_1 wl5_5_2) wl5_5_3) (partsT_node (m := 201642828) (by decide +kernel) wl5_5_4 (partsT_node (m := 202979037) (by decide +kernel) wl5_5_5 wl5_5_6)))
theorem wl5_6_1 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_6 l5_5.Xb (.n (.n .l .l) .l) 193625574 194961783 = true := by decide +kernel
theorem wl5_6_2 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_6 l5_5.Xb (.n .l .l) 194961783 196297992 = true := by decide +kernel
theorem wl5_6_3 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_6 l5_5.Xb (.n (.n .l .l) (.n .l .l)) 196297992 198970410 = true := by decide +kernel
theorem wl5_6_4 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_6 l5_5.Xb (.n (.n .l .l) (.n .l .l)) 198970410 201642828 = true := by decide +kernel
theorem wl5_6_5 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_6 l5_5.Xb (.n .l .l) 201642828 202979037 = true := by decide +kernel
theorem wl5_6_6 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_6 l5_5.Xb (.n .l (.n .l .l)) 202979037 204315246 = true := by decide +kernel
theorem vl5_6 : rowOK (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ (11/50) (47/200) l5_5.Xb l5_6 = true :=
  rowOK_of_tree (Q1 := 193625574) (Q2 := 204315246) (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 198970410) (by decide +kernel) (partsT_node (m := 196297992) (by decide +kernel) (partsT_node (m := 194961783) (by decide +kernel) wl5_6_1 wl5_6_2) wl5_6_3) (partsT_node (m := 201642828) (by decide +kernel) wl5_6_4 (partsT_node (m := 202979037) (by decide +kernel) wl5_6_5 wl5_6_6)))
theorem wl5_7_1 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_7 l5_6.Xb (.n (.n .l .l) (.n .l .l)) 193625574 198970410 = true := by decide +kernel
theorem wl5_7_2 : partsT (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ l5_7 l5_6.Xb (.n (.n .l .l) (.n .l .l)) 198970410 204315246 = true := by decide +kernel
theorem vl5_7 : rowOK (sep (5031/6250) (1)) ⟨3756/625, 0, 40⟩ (11/50) (47/200) l5_6.Xb l5_7 = true :=
  rowOK_of_tree (Q1 := 193625574) (Q2 := 204315246) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 198970410) (by decide +kernel) wl5_7_1 wl5_7_2)
def l5 : Block := ⟨11/50, 47/200, ⟨3756/625, 0, 40⟩, sep (5031/6250) (1), [l5_0, l5_1, l5_2, l5_3, l5_4, l5_5, l5_6, l5_7]⟩
theorem ok_l5 : l5.ok = true :=
  block_ok (by decide +kernel) (rows_cons vl5_0 (rows_cons vl5_1 (rows_cons vl5_2 (rows_cons vl5_3 (rows_cons vl5_4 (rows_cons vl5_5 (rows_cons vl5_6 (rows_cons vl5_7 ((rows_end (by decide +kernel)))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_l5

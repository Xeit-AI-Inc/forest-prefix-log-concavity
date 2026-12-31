import FPL.Rows.High.Check
/-! Low activities: separate budgets, using the same checker as the high rows.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def l6_0 : Row := ⟨33.48378538, 0.0006152608976, 194.2604362, 412.3226095, 0.09455513204, 0.491968351⟩
def l6_1 : Row := ⟨40.50626223, 0.01042870794, 305.6180566, 450.4445686, 0.02328983626, 0.5146033777⟩
def l6_2 : Row := ⟨51.44707656, 0.005714731338, 530.4196835, 2496.37553, 0.02342178534, 0.4240233197⟩
def l6_3 : Row := ⟨68.60411146, 0.005600506688, 1034.277091, 17256.7959, 0.02114326608, 0.418534748⟩
def l6_4 : Row := ⟨94.27612255, 0.006165226296, 2173.223391, 191454.9625, 0.04041256094, 0.4924865351⟩
def l6_5 : Row := ⟨133.6320756, 0.004279336433, 4953.828518, 29097921.38, 0.04831026175, 0.4899877382⟩
def l6_6 : Row := ⟨193.735658, 0.003545342635, 11976.14889, 33176697290.0, 0.08781081213, 0.6073722099⟩
def l6_7 : Row := ⟨259.6130256, 0.002792454641, 25969.92693, 1086690438000000.0, 0.06678066917, 0.7401476839⟩
theorem wl6_0_1 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_0 0 (.n (.n .l .l) (.n .l .l)) 204315245 206939269 = true := by decide +kernel
theorem wl6_0_2 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_0 0 (.n .l (.n .l .l)) 206939269 208251281 = true := by decide +kernel
theorem wl6_0_3 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_0 0 (.n (.n .l .l) (.n .l .l)) 208251281 209563294 = true := by decide +kernel
theorem vl6_0 : rowOK (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ (47/200) (97/400) 0 l6_0 = true :=
  rowOK_of_tree (Q1 := 204315245) (Q2 := 209563294) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 206939269) (by decide +kernel) wl6_0_1 (partsT_node (m := 208251281) (by decide +kernel) wl6_0_2 wl6_0_3))
theorem wl6_1_1 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_1 l6_0.Xb (.n (.n .l .l) (.n .l .l)) 204315245 206939269 = true := by decide +kernel
theorem wl6_1_2 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_1 l6_0.Xb (.n (.n .l .l) (.n .l .l)) 206939269 209563294 = true := by decide +kernel
theorem vl6_1 : rowOK (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ (47/200) (97/400) l6_0.Xb l6_1 = true :=
  rowOK_of_tree (Q1 := 204315245) (Q2 := 209563294) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 206939269) (by decide +kernel) wl6_1_1 wl6_1_2)
theorem wl6_2_1 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_2 l6_1.Xb (.n (.n .l .l) (.n .l .l)) 204315245 206939269 = true := by decide +kernel
theorem wl6_2_2 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_2 l6_1.Xb (.n .l .l) 206939269 208251281 = true := by decide +kernel
theorem wl6_2_3 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_2 l6_1.Xb (.n .l .l) 208251281 208907287 = true := by decide +kernel
theorem wl6_2_4 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_2 l6_1.Xb (.n (.n .l .l) (.n .l .l)) 208907287 209563294 = true := by decide +kernel
theorem vl6_2 : rowOK (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ (47/200) (97/400) l6_1.Xb l6_2 = true :=
  rowOK_of_tree (Q1 := 204315245) (Q2 := 209563294) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 206939269) (by decide +kernel) wl6_2_1 (partsT_node (m := 208251281) (by decide +kernel) wl6_2_2 (partsT_node (m := 208907287) (by decide +kernel) wl6_2_3 wl6_2_4)))
theorem wl6_3_1 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_3 l6_2.Xb (.n (.n .l .l) (.n .l .l)) 204315245 206939269 = true := by decide +kernel
theorem wl6_3_2 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_3 l6_2.Xb (.n (.n .l .l) (.n .l .l)) 206939269 208251281 = true := by decide +kernel
theorem wl6_3_3 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_3 l6_2.Xb (.n (.n .l .l) (.n .l .l)) 208251281 209563294 = true := by decide +kernel
theorem vl6_3 : rowOK (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ (47/200) (97/400) l6_2.Xb l6_3 = true :=
  rowOK_of_tree (Q1 := 204315245) (Q2 := 209563294) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 206939269) (by decide +kernel) wl6_3_1 (partsT_node (m := 208251281) (by decide +kernel) wl6_3_2 wl6_3_3))
theorem wl6_4_1 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_4 l6_3.Xb (.n (.n .l .l) .l) 204315245 205627257 = true := by decide +kernel
theorem wl6_4_2 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_4 l6_3.Xb (.n .l .l) 205627257 206939269 = true := by decide +kernel
theorem wl6_4_3 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_4 l6_3.Xb (.n (.n .l .l) (.n .l .l)) 206939269 209563294 = true := by decide +kernel
theorem vl6_4 : rowOK (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ (47/200) (97/400) l6_3.Xb l6_4 = true :=
  rowOK_of_tree (Q1 := 204315245) (Q2 := 209563294) (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 206939269) (by decide +kernel) (partsT_node (m := 205627257) (by decide +kernel) wl6_4_1 wl6_4_2) wl6_4_3)
theorem wl6_5_1 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_5 l6_4.Xb (.n (.n .l .l) .l) 204315245 205627257 = true := by decide +kernel
theorem wl6_5_2 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_5 l6_4.Xb (.n .l .l) 205627257 206939269 = true := by decide +kernel
theorem wl6_5_3 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_5 l6_4.Xb (.n .l .l) 206939269 208251281 = true := by decide +kernel
theorem wl6_5_4 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_5 l6_4.Xb (.n .l (.n .l .l)) 208251281 209563294 = true := by decide +kernel
theorem vl6_5 : rowOK (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ (47/200) (97/400) l6_4.Xb l6_5 = true :=
  rowOK_of_tree (Q1 := 204315245) (Q2 := 209563294) (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 206939269) (by decide +kernel) (partsT_node (m := 205627257) (by decide +kernel) wl6_5_1 wl6_5_2) (partsT_node (m := 208251281) (by decide +kernel) wl6_5_3 wl6_5_4))
theorem wl6_6_1 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_6 l6_5.Xb (.n (.n .l .l) .l) 204315245 205627257 = true := by decide +kernel
theorem wl6_6_2 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_6 l6_5.Xb (.n .l .l) 205627257 206939269 = true := by decide +kernel
theorem wl6_6_3 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_6 l6_5.Xb (.n .l .l) 206939269 208251281 = true := by decide +kernel
theorem wl6_6_4 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_6 l6_5.Xb (.n .l (.n .l .l)) 208251281 209563294 = true := by decide +kernel
theorem vl6_6 : rowOK (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ (47/200) (97/400) l6_5.Xb l6_6 = true :=
  rowOK_of_tree (Q1 := 204315245) (Q2 := 209563294) (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 206939269) (by decide +kernel) (partsT_node (m := 205627257) (by decide +kernel) wl6_6_1 wl6_6_2) (partsT_node (m := 208251281) (by decide +kernel) wl6_6_3 wl6_6_4))
theorem wl6_7_1 : partsT (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ l6_7 l6_6.Xb (.n .l .l) 204315245 209563294 = true := by decide +kernel
theorem vl6_7 : rowOK (sep (39917/50000) (1)) ⟨55203/10000, 0, 40⟩ (47/200) (97/400) l6_6.Xb l6_7 = true :=
  rowOK_of_tree (Q1 := 204315245) (Q2 := 209563294) (.n .l .l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) wl6_7_1
def l6 : Block := ⟨47/200, 97/400, ⟨55203/10000, 0, 40⟩, sep (39917/50000) (1), [l6_0, l6_1, l6_2, l6_3, l6_4, l6_5, l6_6, l6_7]⟩
theorem ok_l6 : l6.ok = true :=
  block_ok (by decide +kernel) (rows_cons vl6_0 (rows_cons vl6_1 (rows_cons vl6_2 (rows_cons vl6_3 (rows_cons vl6_4 (rows_cons vl6_5 (rows_cons vl6_6 (rows_cons vl6_7 ((rows_end (by decide +kernel)))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_l6

import FPL.Rows.High.Check
/-! Low activities: separate budgets, using the same checker as the high rows.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def l8_0 : Row := ⟨27.10823496, 0.003023200906, 141.4087072, 163.8115838, 0.05920248491, 0.4151917147⟩
def l8_1 : Row := ⟨31.74594462, 0.006004786944, 179.3596047, 314.6637433, 0.09084806284, 0.5419670927⟩
def l8_2 : Row := ⟨39.24427222, 0.009220223371, 294.261112, 429.8969016, 0.02245104089, 0.4652180882⟩
def l8_3 : Row := ⟨50.65999174, 0.005971557039, 531.8724121, 2571.045917, 0.02573065001, 0.4079197193⟩
def l8_4 : Row := ⟨68.66016785, 0.007344083293, 1068.967941, 15180.67184, 0.03842751332, 0.4598358767⟩
def l8_5 : Row := ⟨96.11890011, 0.005021586606, 2330.680635, 650053.6878, 0.0392703791, 0.4608406931⟩
def l8_6 : Row := ⟨138.6671918, 0.004654360127, 5560.705731, 76613727.28, 0.07729490105, 0.5501045672⟩
def l8_7 : Row := ⟨204.5699205, 0.003351036405, 14142.10023, 155504693300.0, 0.09355976824, 0.5989435469⟩
def l8_8 : Row := ⟨252.4418785, 0.002886749329, 28914.2412, 8813832654000000.0, 0.01461831813, 0.7050316084⟩
theorem wl8_0_1 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_0 0 (.n .l (.n .l .l)) 211990761 213369563 = true := by decide +kernel
theorem wl8_0_2 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_0 0 (.n (.n .l .l) (.n .l .l)) 213369563 214748365 = true := by decide +kernel
theorem vl8_0 : rowOK (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ (123/500) (1/4) 0 l8_0 = true :=
  rowOK_of_tree (Q1 := 211990761) (Q2 := 214748365) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 213369563) (by decide +kernel) wl8_0_1 wl8_0_2)
theorem wl8_1_1 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_1 l8_0.Xb (.n .l (.n .l .l)) 211990761 213369563 = true := by decide +kernel
theorem wl8_1_2 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_1 l8_0.Xb (.n (.n .l .l) (.n .l .l)) 213369563 214748365 = true := by decide +kernel
theorem vl8_1 : rowOK (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ (123/500) (1/4) l8_0.Xb l8_1 = true :=
  rowOK_of_tree (Q1 := 211990761) (Q2 := 214748365) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 213369563) (by decide +kernel) wl8_1_1 wl8_1_2)
theorem wl8_2_1 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_2 l8_1.Xb (.n .l (.n .l .l)) 211990761 212680162 = true := by decide +kernel
theorem wl8_2_2 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_2 l8_1.Xb (.n (.n .l .l) (.n .l .l)) 212680162 213369563 = true := by decide +kernel
theorem wl8_2_3 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_2 l8_1.Xb (.n (.n .l .l) (.n .l .l)) 213369563 214058964 = true := by decide +kernel
theorem wl8_2_4 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_2 l8_1.Xb (.n (.n .l .l) (.n .l .l)) 214058964 214748365 = true := by decide +kernel
theorem vl8_2 : rowOK (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ (123/500) (1/4) l8_1.Xb l8_2 = true :=
  rowOK_of_tree (Q1 := 211990761) (Q2 := 214748365) (.n (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 213369563) (by decide +kernel) (partsT_node (m := 212680162) (by decide +kernel) wl8_2_1 wl8_2_2) (partsT_node (m := 214058964) (by decide +kernel) wl8_2_3 wl8_2_4))
theorem wl8_3_1 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_3 l8_2.Xb (.n .l .l) 211990761 213369563 = true := by decide +kernel
theorem wl8_3_2 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_3 l8_2.Xb (.n .l (.n .l .l)) 213369563 214748365 = true := by decide +kernel
theorem vl8_3 : rowOK (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ (123/500) (1/4) l8_2.Xb l8_3 = true :=
  rowOK_of_tree (Q1 := 211990761) (Q2 := 214748365) (.n (.n .l .l) (.n .l (.n .l .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 213369563) (by decide +kernel) wl8_3_1 wl8_3_2)
theorem wl8_4_1 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_4 l8_3.Xb (.n (.n .l .l) (.n .l .l)) 211990761 213369563 = true := by decide +kernel
theorem wl8_4_2 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_4 l8_3.Xb (.n (.n .l .l) (.n .l .l)) 213369563 214748365 = true := by decide +kernel
theorem vl8_4 : rowOK (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ (123/500) (1/4) l8_3.Xb l8_4 = true :=
  rowOK_of_tree (Q1 := 211990761) (Q2 := 214748365) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 213369563) (by decide +kernel) wl8_4_1 wl8_4_2)
theorem wl8_5_1 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_5 l8_4.Xb (.n .l (.n .l .l)) 211990761 213369563 = true := by decide +kernel
theorem wl8_5_2 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_5 l8_4.Xb (.n (.n .l .l) .l) 213369563 214748365 = true := by decide +kernel
theorem vl8_5 : rowOK (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ (123/500) (1/4) l8_4.Xb l8_5 = true :=
  rowOK_of_tree (Q1 := 211990761) (Q2 := 214748365) (.n (.n .l (.n .l .l)) (.n (.n .l .l) .l)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 213369563) (by decide +kernel) wl8_5_1 wl8_5_2)
theorem wl8_6_1 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_6 l8_5.Xb (.n (.n .l .l) .l) 211990761 213369563 = true := by decide +kernel
theorem wl8_6_2 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_6 l8_5.Xb (.n .l (.n .l .l)) 213369563 214748365 = true := by decide +kernel
theorem vl8_6 : rowOK (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ (123/500) (1/4) l8_5.Xb l8_6 = true :=
  rowOK_of_tree (Q1 := 211990761) (Q2 := 214748365) (.n (.n (.n .l .l) .l) (.n .l (.n .l .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 213369563) (by decide +kernel) wl8_6_1 wl8_6_2)
theorem wl8_7_1 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_7 l8_6.Xb (.n (.n .l .l) (.n .l .l)) 211990761 213369563 = true := by decide +kernel
theorem wl8_7_2 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_7 l8_6.Xb (.n .l (.n .l .l)) 213369563 214748365 = true := by decide +kernel
theorem vl8_7 : rowOK (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ (123/500) (1/4) l8_6.Xb l8_7 = true :=
  rowOK_of_tree (Q1 := 211990761) (Q2 := 214748365) (.n (.n (.n .l .l) (.n .l .l)) (.n .l (.n .l .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 213369563) (by decide +kernel) wl8_7_1 wl8_7_2)
theorem wl8_8_1 : partsT (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ l8_8 l8_7.Xb .l 211990761 214748365 = true := by decide +kernel
theorem vl8_8 : rowOK (sep (39693/50000) (1)) ⟨50757/10000, 0, 40⟩ (123/500) (1/4) l8_7.Xb l8_8 = true :=
  rowOK_of_tree (Q1 := 211990761) (Q2 := 214748365) .l (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) wl8_8_1
def l8 : Block := ⟨123/500, 1/4, ⟨50757/10000, 0, 40⟩, sep (39693/50000) (1), [l8_0, l8_1, l8_2, l8_3, l8_4, l8_5, l8_6, l8_7, l8_8]⟩
theorem ok_l8 : l8.ok = true :=
  block_ok (by decide +kernel) (rows_cons vl8_0 (rows_cons vl8_1 (rows_cons vl8_2 (rows_cons vl8_3 (rows_cons vl8_4 (rows_cons vl8_5 (rows_cons vl8_6 (rows_cons vl8_7 (rows_cons vl8_8 ((rows_end (by decide +kernel))))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_l8

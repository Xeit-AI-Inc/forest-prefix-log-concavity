import FPL.Rows.High.Check
/-! Low activities: separate budgets, using the same checker as the high rows.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def l7_0 : Row := ⟨31.4824218, 0.01215600099, 173.0790593, 225.0769045, 0.06953298864, 0.6022529032⟩
def l7_1 : Row := ⟨38.70847461, 0.005938148647, 281.856926, 481.6338728, 0.02401214153, 0.4242833198⟩
def l7_2 : Row := ⟨49.9683366, 0.008719924036, 506.8559739, 1412.418369, 0.0269354662, 0.4489287511⟩
def l7_3 : Row := ⟨67.35727938, 0.004935433304, 1010.378943, 18474.14615, 0.01948715682, 0.3831240636⟩
def l7_4 : Row := ⟨93.99382657, 0.006360574685, 2167.284118, 185665.5728, 0.0512034797, 0.5160740125⟩
def l7_5 : Row := ⟨135.0887403, 0.004772178849, 5125.278178, 28160900.55, 0.07293783942, 0.5510704189⟩
def l7_6 : Row := ⟨198.8672442, 0.003486814013, 13007.10337, 100282115300.0, 0.09881220596, 0.5970689834⟩
def l7_7 : Row := ⟨254.6487083, 0.002866284971, 27677.80363, 3706771828000000.0, 0.0364881356, 0.7183226203⟩
theorem wl7_0_1 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_0 0 (.n (.n .l .l) (.n .l .l)) 209563293 210777027 = true := by decide +kernel
theorem wl7_0_2 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_0 0 (.n (.n .l .l) (.n .l .l)) 210777027 211990762 = true := by decide +kernel
theorem vl7_0 : rowOK (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ (97/400) (123/500) 0 l7_0 = true :=
  rowOK_of_tree (Q1 := 209563293) (Q2 := 211990762) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 210777027) (by decide +kernel) wl7_0_1 wl7_0_2)
theorem wl7_1_1 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_1 l7_0.Xb (.n .l (.n .l .l)) 209563293 210777027 = true := by decide +kernel
theorem wl7_1_2 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_1 l7_0.Xb (.n .l .l) 210777027 211383894 = true := by decide +kernel
theorem wl7_1_3 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_1 l7_0.Xb (.n (.n .l .l) (.n .l .l)) 211383894 211990762 = true := by decide +kernel
theorem vl7_1 : rowOK (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ (97/400) (123/500) l7_0.Xb l7_1 = true :=
  rowOK_of_tree (Q1 := 209563293) (Q2 := 211990762) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 210777027) (by decide +kernel) wl7_1_1 (partsT_node (m := 211383894) (by decide +kernel) wl7_1_2 wl7_1_3))
theorem wl7_2_1 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_2 l7_1.Xb (.n (.n .l .l) (.n .l .l)) 209563293 210170160 = true := by decide +kernel
theorem wl7_2_2 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_2 l7_1.Xb (.n (.n .l .l) (.n .l .l)) 210170160 210777027 = true := by decide +kernel
theorem wl7_2_3 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_2 l7_1.Xb (.n (.n .l .l) (.n .l .l)) 210777027 211383894 = true := by decide +kernel
theorem wl7_2_4 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_2 l7_1.Xb (.n (.n .l .l) (.n .l .l)) 211383894 211990762 = true := by decide +kernel
theorem vl7_2 : rowOK (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ (97/400) (123/500) l7_1.Xb l7_2 = true :=
  rowOK_of_tree (Q1 := 209563293) (Q2 := 211990762) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 210777027) (by decide +kernel) (partsT_node (m := 210170160) (by decide +kernel) wl7_2_1 wl7_2_2) (partsT_node (m := 211383894) (by decide +kernel) wl7_2_3 wl7_2_4))
theorem wl7_3_1 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_3 l7_2.Xb (.n .l .l) 209563293 210777027 = true := by decide +kernel
theorem wl7_3_2 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_3 l7_2.Xb (.n .l .l) 210777027 211383894 = true := by decide +kernel
theorem wl7_3_3 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_3 l7_2.Xb (.n .l (.n .l .l)) 211383894 211990762 = true := by decide +kernel
theorem vl7_3 : rowOK (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ (97/400) (123/500) l7_2.Xb l7_3 = true :=
  rowOK_of_tree (Q1 := 209563293) (Q2 := 211990762) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 210777027) (by decide +kernel) wl7_3_1 (partsT_node (m := 211383894) (by decide +kernel) wl7_3_2 wl7_3_3))
theorem wl7_4_1 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_4 l7_3.Xb (.n (.n .l .l) (.n .l .l)) 209563293 210777027 = true := by decide +kernel
theorem wl7_4_2 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_4 l7_3.Xb (.n (.n .l .l) (.n .l .l)) 210777027 211990762 = true := by decide +kernel
theorem vl7_4 : rowOK (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ (97/400) (123/500) l7_3.Xb l7_4 = true :=
  rowOK_of_tree (Q1 := 209563293) (Q2 := 211990762) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 210777027) (by decide +kernel) wl7_4_1 wl7_4_2)
theorem wl7_5_1 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_5 l7_4.Xb (.n (.n .l .l) .l) 209563293 210777027 = true := by decide +kernel
theorem wl7_5_2 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_5 l7_4.Xb (.n .l .l) 210777027 211990762 = true := by decide +kernel
theorem vl7_5 : rowOK (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ (97/400) (123/500) l7_4.Xb l7_5 = true :=
  rowOK_of_tree (Q1 := 209563293) (Q2 := 211990762) (.n (.n (.n .l .l) .l) (.n .l .l)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 210777027) (by decide +kernel) wl7_5_1 wl7_5_2)
theorem wl7_6_1 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_6 l7_5.Xb (.n (.n .l .l) .l) 209563293 210777027 = true := by decide +kernel
theorem wl7_6_2 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_6 l7_5.Xb (.n .l (.n .l (.n .l .l))) 210777027 211990762 = true := by decide +kernel
theorem vl7_6 : rowOK (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ (97/400) (123/500) l7_5.Xb l7_6 = true :=
  rowOK_of_tree (Q1 := 209563293) (Q2 := 211990762) (.n (.n (.n .l .l) .l) (.n .l (.n .l (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 210777027) (by decide +kernel) wl7_6_1 wl7_6_2)
theorem wl7_7_1 : partsT (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ l7_7 l7_6.Xb .l 209563293 211990762 = true := by decide +kernel
theorem vl7_7 : rowOK (sep (19881/25000) (1)) ⟨13269/2500, 0, 40⟩ (97/400) (123/500) l7_6.Xb l7_7 = true :=
  rowOK_of_tree (Q1 := 209563293) (Q2 := 211990762) .l (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) wl7_7_1
def l7 : Block := ⟨97/400, 123/500, ⟨13269/2500, 0, 40⟩, sep (19881/25000) (1), [l7_0, l7_1, l7_2, l7_3, l7_4, l7_5, l7_6, l7_7]⟩
theorem ok_l7 : l7.ok = true :=
  block_ok (by decide +kernel) (rows_cons vl7_0 (rows_cons vl7_1 (rows_cons vl7_2 (rows_cons vl7_3 (rows_cons vl7_4 (rows_cons vl7_5 (rows_cons vl7_6 (rows_cons vl7_7 ((rows_end (by decide +kernel)))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_l7

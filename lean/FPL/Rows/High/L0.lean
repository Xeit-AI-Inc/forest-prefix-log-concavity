import FPL.Rows.High.Check
/-! Low activities: separate budgets, using the same checker as the high rows.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def l0_0 : Row := ⟨353.7535482, 0.0007575375449, 20938.5306, 48798980450000.0, (-0.03699406934), 0.667123446⟩
def l0_1 : Row := ⟨396.2039739, 0.0015601878, 24587.12006, 1855867663000.0, (-0.01707627451), 0.7929488578⟩
def l0_2 : Row := ⟨443.7484508, 0.001385751634, 31630.7723, 551632751700000.0, (-0.001511578632), 0.7401910174⟩
def l0_3 : Row := ⟨485.9905362, 0.0008733300655, 37376.25516, 142455741400000000, (-0.007856886615), 0.7034715606⟩
theorem wl0_0_1 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 97168996 98865955 = true := by decide +kernel
theorem wl0_0_2 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 98865955 99714435 = true := by decide +kernel
theorem wl0_0_3 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 99714435 100562915 = true := by decide +kernel
theorem wl0_0_4 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 100562915 101411394 = true := by decide +kernel
theorem wl0_0_5 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 101411394 102259874 = true := by decide +kernel
theorem wl0_0_6 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 102259874 103108354 = true := by decide +kernel
theorem wl0_0_7 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 103108354 103956834 = true := by decide +kernel
theorem wl0_0_8 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 103956834 104805313 = true := by decide +kernel
theorem wl0_0_9 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 104805313 105653793 = true := by decide +kernel
theorem wl0_0_10 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 105653793 106502273 = true := by decide +kernel
theorem wl0_0_11 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 106502273 107350753 = true := by decide +kernel
theorem wl0_0_12 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 107350753 108199233 = true := by decide +kernel
theorem wl0_0_13 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 108199233 109047713 = true := by decide +kernel
theorem wl0_0_14 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 109047713 109896193 = true := by decide +kernel
theorem wl0_0_15 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_0 0 .l 109896193 110744673 = true := by decide +kernel
theorem vl0_0 : rowOK (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ (199/2000) (23/200) 0 l0_0 = true :=
  rowOK_of_tree (Q1 := 97168996) (Q2 := 110744673) (.n (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 103956834) (by decide +kernel) (partsT_node (m := 100562915) (by decide +kernel) (partsT_node (m := 98865955) (by decide +kernel) wl0_0_1 (partsT_node (m := 99714435) (by decide +kernel) wl0_0_2 wl0_0_3)) (partsT_node (m := 102259874) (by decide +kernel) (partsT_node (m := 101411394) (by decide +kernel) wl0_0_4 wl0_0_5) (partsT_node (m := 103108354) (by decide +kernel) wl0_0_6 wl0_0_7))) (partsT_node (m := 107350753) (by decide +kernel) (partsT_node (m := 105653793) (by decide +kernel) (partsT_node (m := 104805313) (by decide +kernel) wl0_0_8 wl0_0_9) (partsT_node (m := 106502273) (by decide +kernel) wl0_0_10 wl0_0_11)) (partsT_node (m := 109047713) (by decide +kernel) (partsT_node (m := 108199233) (by decide +kernel) wl0_0_12 wl0_0_13) (partsT_node (m := 109896193) (by decide +kernel) wl0_0_14 wl0_0_15))))
theorem wl0_1_1 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 97168996 97593235 = true := by decide +kernel
theorem wl0_1_2 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 97593235 98017475 = true := by decide +kernel
theorem wl0_1_3 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 98017475 98865955 = true := by decide +kernel
theorem wl0_1_4 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 98865955 99714435 = true := by decide +kernel
theorem wl0_1_5 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 99714435 100562915 = true := by decide +kernel
theorem wl0_1_6 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 100562915 101411394 = true := by decide +kernel
theorem wl0_1_7 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 101411394 102259874 = true := by decide +kernel
theorem wl0_1_8 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 102259874 103108354 = true := by decide +kernel
theorem wl0_1_9 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 103108354 103956834 = true := by decide +kernel
theorem wl0_1_10 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 103956834 104805313 = true := by decide +kernel
theorem wl0_1_11 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 104805313 105653793 = true := by decide +kernel
theorem wl0_1_12 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 105653793 106502273 = true := by decide +kernel
theorem wl0_1_13 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 106502273 107350753 = true := by decide +kernel
theorem wl0_1_14 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 107350753 108199233 = true := by decide +kernel
theorem wl0_1_15 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 108199233 109047713 = true := by decide +kernel
theorem wl0_1_16 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 109047713 109896193 = true := by decide +kernel
theorem wl0_1_17 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_1 l0_0.Xb .l 109896193 110744673 = true := by decide +kernel
theorem vl0_1 : rowOK (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ (199/2000) (23/200) l0_0.Xb l0_1 = true :=
  rowOK_of_tree (Q1 := 97168996) (Q2 := 110744673) (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 103956834) (by decide +kernel) (partsT_node (m := 100562915) (by decide +kernel) (partsT_node (m := 98865955) (by decide +kernel) (partsT_node (m := 98017475) (by decide +kernel) (partsT_node (m := 97593235) (by decide +kernel) wl0_1_1 wl0_1_2) wl0_1_3) (partsT_node (m := 99714435) (by decide +kernel) wl0_1_4 wl0_1_5)) (partsT_node (m := 102259874) (by decide +kernel) (partsT_node (m := 101411394) (by decide +kernel) wl0_1_6 wl0_1_7) (partsT_node (m := 103108354) (by decide +kernel) wl0_1_8 wl0_1_9))) (partsT_node (m := 107350753) (by decide +kernel) (partsT_node (m := 105653793) (by decide +kernel) (partsT_node (m := 104805313) (by decide +kernel) wl0_1_10 wl0_1_11) (partsT_node (m := 106502273) (by decide +kernel) wl0_1_12 wl0_1_13)) (partsT_node (m := 109047713) (by decide +kernel) (partsT_node (m := 108199233) (by decide +kernel) wl0_1_14 wl0_1_15) (partsT_node (m := 109896193) (by decide +kernel) wl0_1_16 wl0_1_17))))
theorem wl0_2_1 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 97168996 98017475 = true := by decide +kernel
theorem wl0_2_2 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 98017475 98865955 = true := by decide +kernel
theorem wl0_2_3 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 98865955 99714435 = true := by decide +kernel
theorem wl0_2_4 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 99714435 100562915 = true := by decide +kernel
theorem wl0_2_5 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 100562915 101411394 = true := by decide +kernel
theorem wl0_2_6 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 101411394 102259874 = true := by decide +kernel
theorem wl0_2_7 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 102259874 103108354 = true := by decide +kernel
theorem wl0_2_8 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 103108354 103956834 = true := by decide +kernel
theorem wl0_2_9 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 103956834 104805313 = true := by decide +kernel
theorem wl0_2_10 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 104805313 105653793 = true := by decide +kernel
theorem wl0_2_11 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 105653793 106502273 = true := by decide +kernel
theorem wl0_2_12 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 106502273 107350753 = true := by decide +kernel
theorem wl0_2_13 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 107350753 108199233 = true := by decide +kernel
theorem wl0_2_14 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 108199233 109047713 = true := by decide +kernel
theorem wl0_2_15 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 109047713 109896193 = true := by decide +kernel
theorem wl0_2_16 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_2 l0_1.Xb .l 109896193 110744673 = true := by decide +kernel
theorem vl0_2 : rowOK (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ (199/2000) (23/200) l0_1.Xb l0_2 = true :=
  rowOK_of_tree (Q1 := 97168996) (Q2 := 110744673) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 103956834) (by decide +kernel) (partsT_node (m := 100562915) (by decide +kernel) (partsT_node (m := 98865955) (by decide +kernel) (partsT_node (m := 98017475) (by decide +kernel) wl0_2_1 wl0_2_2) (partsT_node (m := 99714435) (by decide +kernel) wl0_2_3 wl0_2_4)) (partsT_node (m := 102259874) (by decide +kernel) (partsT_node (m := 101411394) (by decide +kernel) wl0_2_5 wl0_2_6) (partsT_node (m := 103108354) (by decide +kernel) wl0_2_7 wl0_2_8))) (partsT_node (m := 107350753) (by decide +kernel) (partsT_node (m := 105653793) (by decide +kernel) (partsT_node (m := 104805313) (by decide +kernel) wl0_2_9 wl0_2_10) (partsT_node (m := 106502273) (by decide +kernel) wl0_2_11 wl0_2_12)) (partsT_node (m := 109047713) (by decide +kernel) (partsT_node (m := 108199233) (by decide +kernel) wl0_2_13 wl0_2_14) (partsT_node (m := 109896193) (by decide +kernel) wl0_2_15 wl0_2_16))))
theorem wl0_3_1 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 97168996 98017475 = true := by decide +kernel
theorem wl0_3_2 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 98017475 98865955 = true := by decide +kernel
theorem wl0_3_3 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 98865955 99714435 = true := by decide +kernel
theorem wl0_3_4 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 99714435 100562915 = true := by decide +kernel
theorem wl0_3_5 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 100562915 101411394 = true := by decide +kernel
theorem wl0_3_6 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 101411394 102259874 = true := by decide +kernel
theorem wl0_3_7 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 102259874 103108354 = true := by decide +kernel
theorem wl0_3_8 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 103108354 103956834 = true := by decide +kernel
theorem wl0_3_9 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 103956834 104805313 = true := by decide +kernel
theorem wl0_3_10 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 104805313 105653793 = true := by decide +kernel
theorem wl0_3_11 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 105653793 106502273 = true := by decide +kernel
theorem wl0_3_12 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 106502273 107350753 = true := by decide +kernel
theorem wl0_3_13 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 107350753 108199233 = true := by decide +kernel
theorem wl0_3_14 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 108199233 109047713 = true := by decide +kernel
theorem wl0_3_15 : partsT (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ l0_3 l0_2.Xb .l 109047713 110744673 = true := by decide +kernel
theorem vl0_3 : rowOK (sep (88387/100000) (1)) ⟨162883/5000, 0, 40⟩ (199/2000) (23/200) l0_2.Xb l0_3 = true :=
  rowOK_of_tree (Q1 := 97168996) (Q2 := 110744673) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 103956834) (by decide +kernel) (partsT_node (m := 100562915) (by decide +kernel) (partsT_node (m := 98865955) (by decide +kernel) (partsT_node (m := 98017475) (by decide +kernel) wl0_3_1 wl0_3_2) (partsT_node (m := 99714435) (by decide +kernel) wl0_3_3 wl0_3_4)) (partsT_node (m := 102259874) (by decide +kernel) (partsT_node (m := 101411394) (by decide +kernel) wl0_3_5 wl0_3_6) (partsT_node (m := 103108354) (by decide +kernel) wl0_3_7 wl0_3_8))) (partsT_node (m := 107350753) (by decide +kernel) (partsT_node (m := 105653793) (by decide +kernel) (partsT_node (m := 104805313) (by decide +kernel) wl0_3_9 wl0_3_10) (partsT_node (m := 106502273) (by decide +kernel) wl0_3_11 wl0_3_12)) (partsT_node (m := 109047713) (by decide +kernel) (partsT_node (m := 108199233) (by decide +kernel) wl0_3_13 wl0_3_14) wl0_3_15)))
def l0 : Block := ⟨199/2000, 23/200, ⟨162883/5000, 0, 40⟩, sep (88387/100000) (1), [l0_0, l0_1, l0_2, l0_3]⟩
theorem ok_l0 : l0.ok = true :=
  block_ok (by decide +kernel) (rows_cons vl0_0 (rows_cons vl0_1 (rows_cons vl0_2 (rows_cons vl0_3 ((rows_end (by decide +kernel)))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_l0

import FPL.Rows.High.Check
/-! Low activities: separate budgets, using the same checker as the high rows.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def l1_0 : Row := ⟨252.7702647, 0.000998086055, 10900.9234, 43813288530.0, (-0.02393409646), 0.6238707857⟩
def l1_1 : Row := ⟨295.7412098, 0.002239647507, 14518.50266, 27136335.76, 0.005362336813, 0.7542061704⟩
def l1_2 : Row := ⟨346.0172154, 0.001921152831, 21637.98668, 379213340.0, 0.006028730953, 0.7372800079⟩
def l1_3 : Row := ⟨404.840142, 0.001346628942, 30951.9906, 610345100400000.0, 0.003866415859, 0.6918274573⟩
def l1_4 : Row := ⟨432.4265194, 0.001082781078, 37405.59755, 556691341600000000, (-0.02055583332), 0.7195574126⟩
theorem wl1_0_1 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 110744672 111543618 = true := by decide +kernel
theorem wl1_0_2 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 111543618 112342565 = true := by decide +kernel
theorem wl1_0_3 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 112342565 113141512 = true := by decide +kernel
theorem wl1_0_4 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 113141512 113940459 = true := by decide +kernel
theorem wl1_0_5 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 113940459 114739405 = true := by decide +kernel
theorem wl1_0_6 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 114739405 115538352 = true := by decide +kernel
theorem wl1_0_7 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 115538352 116337299 = true := by decide +kernel
theorem wl1_0_8 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 116337299 117136246 = true := by decide +kernel
theorem wl1_0_9 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 117136246 117935192 = true := by decide +kernel
theorem wl1_0_10 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 117935192 118734139 = true := by decide +kernel
theorem wl1_0_11 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 118734139 119533086 = true := by decide +kernel
theorem wl1_0_12 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 119533086 120332033 = true := by decide +kernel
theorem wl1_0_13 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 120332033 121130980 = true := by decide +kernel
theorem wl1_0_14 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 121130980 121929927 = true := by decide +kernel
theorem wl1_0_15 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 121929927 122728874 = true := by decide +kernel
theorem wl1_0_16 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_0 0 .l 122728874 123527821 = true := by decide +kernel
theorem vl1_0 : rowOK (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ (23/200) (13/100) 0 l1_0 = true :=
  rowOK_of_tree (Q1 := 110744672) (Q2 := 123527821) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 117136246) (by decide +kernel) (partsT_node (m := 113940459) (by decide +kernel) (partsT_node (m := 112342565) (by decide +kernel) (partsT_node (m := 111543618) (by decide +kernel) wl1_0_1 wl1_0_2) (partsT_node (m := 113141512) (by decide +kernel) wl1_0_3 wl1_0_4)) (partsT_node (m := 115538352) (by decide +kernel) (partsT_node (m := 114739405) (by decide +kernel) wl1_0_5 wl1_0_6) (partsT_node (m := 116337299) (by decide +kernel) wl1_0_7 wl1_0_8))) (partsT_node (m := 120332033) (by decide +kernel) (partsT_node (m := 118734139) (by decide +kernel) (partsT_node (m := 117935192) (by decide +kernel) wl1_0_9 wl1_0_10) (partsT_node (m := 119533086) (by decide +kernel) wl1_0_11 wl1_0_12)) (partsT_node (m := 121929927) (by decide +kernel) (partsT_node (m := 121130980) (by decide +kernel) wl1_0_13 wl1_0_14) (partsT_node (m := 122728874) (by decide +kernel) wl1_0_15 wl1_0_16))))
theorem wl1_1_1 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 110744672 111144145 = true := by decide +kernel
theorem wl1_1_2 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 111144145 111543618 = true := by decide +kernel
theorem wl1_1_3 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 111543618 112342565 = true := by decide +kernel
theorem wl1_1_4 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 112342565 113141512 = true := by decide +kernel
theorem wl1_1_5 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 113141512 113940459 = true := by decide +kernel
theorem wl1_1_6 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 113940459 114739405 = true := by decide +kernel
theorem wl1_1_7 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 114739405 115538352 = true := by decide +kernel
theorem wl1_1_8 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 115538352 117136246 = true := by decide +kernel
theorem wl1_1_9 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 117136246 117935192 = true := by decide +kernel
theorem wl1_1_10 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 117935192 118734139 = true := by decide +kernel
theorem wl1_1_11 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 118734139 119533086 = true := by decide +kernel
theorem wl1_1_12 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 119533086 120332033 = true := by decide +kernel
theorem wl1_1_13 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 120332033 121130980 = true := by decide +kernel
theorem wl1_1_14 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 121130980 121929927 = true := by decide +kernel
theorem wl1_1_15 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 121929927 122728874 = true := by decide +kernel
theorem wl1_1_16 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_1 l1_0.Xb .l 122728874 123527821 = true := by decide +kernel
theorem vl1_1 : rowOK (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ (23/200) (13/100) l1_0.Xb l1_1 = true :=
  rowOK_of_tree (Q1 := 110744672) (Q2 := 123527821) (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 117136246) (by decide +kernel) (partsT_node (m := 113940459) (by decide +kernel) (partsT_node (m := 112342565) (by decide +kernel) (partsT_node (m := 111543618) (by decide +kernel) (partsT_node (m := 111144145) (by decide +kernel) wl1_1_1 wl1_1_2) wl1_1_3) (partsT_node (m := 113141512) (by decide +kernel) wl1_1_4 wl1_1_5)) (partsT_node (m := 115538352) (by decide +kernel) (partsT_node (m := 114739405) (by decide +kernel) wl1_1_6 wl1_1_7) wl1_1_8)) (partsT_node (m := 120332033) (by decide +kernel) (partsT_node (m := 118734139) (by decide +kernel) (partsT_node (m := 117935192) (by decide +kernel) wl1_1_9 wl1_1_10) (partsT_node (m := 119533086) (by decide +kernel) wl1_1_11 wl1_1_12)) (partsT_node (m := 121929927) (by decide +kernel) (partsT_node (m := 121130980) (by decide +kernel) wl1_1_13 wl1_1_14) (partsT_node (m := 122728874) (by decide +kernel) wl1_1_15 wl1_1_16))))
theorem wl1_2_1 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 110744672 111543618 = true := by decide +kernel
theorem wl1_2_2 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 111543618 112342565 = true := by decide +kernel
theorem wl1_2_3 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 112342565 113141512 = true := by decide +kernel
theorem wl1_2_4 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 113141512 113940459 = true := by decide +kernel
theorem wl1_2_5 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 113940459 114739405 = true := by decide +kernel
theorem wl1_2_6 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 114739405 115538352 = true := by decide +kernel
theorem wl1_2_7 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 115538352 116337299 = true := by decide +kernel
theorem wl1_2_8 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 116337299 117136246 = true := by decide +kernel
theorem wl1_2_9 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 117136246 117935192 = true := by decide +kernel
theorem wl1_2_10 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 117935192 118734139 = true := by decide +kernel
theorem wl1_2_11 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 118734139 119533086 = true := by decide +kernel
theorem wl1_2_12 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 119533086 120332033 = true := by decide +kernel
theorem wl1_2_13 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 120332033 121130980 = true := by decide +kernel
theorem wl1_2_14 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 121130980 121929927 = true := by decide +kernel
theorem wl1_2_15 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 121929927 122728874 = true := by decide +kernel
theorem wl1_2_16 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_2 l1_1.Xb .l 122728874 123527821 = true := by decide +kernel
theorem vl1_2 : rowOK (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ (23/200) (13/100) l1_1.Xb l1_2 = true :=
  rowOK_of_tree (Q1 := 110744672) (Q2 := 123527821) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 117136246) (by decide +kernel) (partsT_node (m := 113940459) (by decide +kernel) (partsT_node (m := 112342565) (by decide +kernel) (partsT_node (m := 111543618) (by decide +kernel) wl1_2_1 wl1_2_2) (partsT_node (m := 113141512) (by decide +kernel) wl1_2_3 wl1_2_4)) (partsT_node (m := 115538352) (by decide +kernel) (partsT_node (m := 114739405) (by decide +kernel) wl1_2_5 wl1_2_6) (partsT_node (m := 116337299) (by decide +kernel) wl1_2_7 wl1_2_8))) (partsT_node (m := 120332033) (by decide +kernel) (partsT_node (m := 118734139) (by decide +kernel) (partsT_node (m := 117935192) (by decide +kernel) wl1_2_9 wl1_2_10) (partsT_node (m := 119533086) (by decide +kernel) wl1_2_11 wl1_2_12)) (partsT_node (m := 121929927) (by decide +kernel) (partsT_node (m := 121130980) (by decide +kernel) wl1_2_13 wl1_2_14) (partsT_node (m := 122728874) (by decide +kernel) wl1_2_15 wl1_2_16))))
theorem wl1_3_1 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 110744672 111543618 = true := by decide +kernel
theorem wl1_3_2 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 111543618 112342565 = true := by decide +kernel
theorem wl1_3_3 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 112342565 113141512 = true := by decide +kernel
theorem wl1_3_4 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 113141512 113940459 = true := by decide +kernel
theorem wl1_3_5 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 113940459 114739405 = true := by decide +kernel
theorem wl1_3_6 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 114739405 115538352 = true := by decide +kernel
theorem wl1_3_7 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 115538352 116337299 = true := by decide +kernel
theorem wl1_3_8 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 116337299 117136246 = true := by decide +kernel
theorem wl1_3_9 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 117136246 117935192 = true := by decide +kernel
theorem wl1_3_10 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 117935192 118734139 = true := by decide +kernel
theorem wl1_3_11 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 118734139 119533086 = true := by decide +kernel
theorem wl1_3_12 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 119533086 120332033 = true := by decide +kernel
theorem wl1_3_13 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 120332033 121130980 = true := by decide +kernel
theorem wl1_3_14 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 121130980 121929927 = true := by decide +kernel
theorem wl1_3_15 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 121929927 122728874 = true := by decide +kernel
theorem wl1_3_16 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_3 l1_2.Xb .l 122728874 123527821 = true := by decide +kernel
theorem vl1_3 : rowOK (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ (23/200) (13/100) l1_2.Xb l1_3 = true :=
  rowOK_of_tree (Q1 := 110744672) (Q2 := 123527821) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 117136246) (by decide +kernel) (partsT_node (m := 113940459) (by decide +kernel) (partsT_node (m := 112342565) (by decide +kernel) (partsT_node (m := 111543618) (by decide +kernel) wl1_3_1 wl1_3_2) (partsT_node (m := 113141512) (by decide +kernel) wl1_3_3 wl1_3_4)) (partsT_node (m := 115538352) (by decide +kernel) (partsT_node (m := 114739405) (by decide +kernel) wl1_3_5 wl1_3_6) (partsT_node (m := 116337299) (by decide +kernel) wl1_3_7 wl1_3_8))) (partsT_node (m := 120332033) (by decide +kernel) (partsT_node (m := 118734139) (by decide +kernel) (partsT_node (m := 117935192) (by decide +kernel) wl1_3_9 wl1_3_10) (partsT_node (m := 119533086) (by decide +kernel) wl1_3_11 wl1_3_12)) (partsT_node (m := 121929927) (by decide +kernel) (partsT_node (m := 121130980) (by decide +kernel) wl1_3_13 wl1_3_14) (partsT_node (m := 122728874) (by decide +kernel) wl1_3_15 wl1_3_16))))
theorem wl1_4_1 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_4 l1_3.Xb .l 110744672 112342565 = true := by decide +kernel
theorem wl1_4_2 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_4 l1_3.Xb .l 112342565 113940459 = true := by decide +kernel
theorem wl1_4_3 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_4 l1_3.Xb .l 113940459 115538352 = true := by decide +kernel
theorem wl1_4_4 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_4 l1_3.Xb .l 115538352 117136246 = true := by decide +kernel
theorem wl1_4_5 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_4 l1_3.Xb .l 117136246 118734139 = true := by decide +kernel
theorem wl1_4_6 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_4 l1_3.Xb .l 118734139 120332033 = true := by decide +kernel
theorem wl1_4_7 : partsT (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ l1_4 l1_3.Xb .l 120332033 123527821 = true := by decide +kernel
theorem vl1_4 : rowOK (sep (87063/100000) (1)) ⟨49709/2000, 0, 40⟩ (23/200) (13/100) l1_3.Xb l1_4 = true :=
  rowOK_of_tree (Q1 := 110744672) (Q2 := 123527821) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 117136246) (by decide +kernel) (partsT_node (m := 113940459) (by decide +kernel) (partsT_node (m := 112342565) (by decide +kernel) wl1_4_1 wl1_4_2) (partsT_node (m := 115538352) (by decide +kernel) wl1_4_3 wl1_4_4)) (partsT_node (m := 120332033) (by decide +kernel) (partsT_node (m := 118734139) (by decide +kernel) wl1_4_5 wl1_4_6) wl1_4_7))
def l1 : Block := ⟨23/200, 13/100, ⟨49709/2000, 0, 40⟩, sep (87063/100000) (1), [l1_0, l1_1, l1_2, l1_3, l1_4]⟩
theorem ok_l1 : l1.ok = true :=
  block_ok (by decide +kernel) (rows_cons vl1_0 (rows_cons vl1_1 (rows_cons vl1_2 (rows_cons vl1_3 (rows_cons vl1_4 ((rows_end (by decide +kernel))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_l1

import FPL.Rows.High.Check
/-! Low activities: separate budgets, using the same checker as the high rows.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def l2_0 : Row := ⟨143.7248931, 0.002181150935, 3500.615307, 5332678.469, 0.002461402602, 0.5853295232⟩
def l2_1 : Row := ⟨158.0774554, 0.004104957373, 4691.705877, 8960934.141, (-0.04554500457), 0.5659023283⟩
def l2_2 : Row := ⟨176.6576324, 0.005162457639, 6085.63412, 49122.63838, (-0.0113632242), 0.6019932866⟩
def l2_3 : Row := ⟨200.3270181, 0.004428096422, 8013.13034, 168390.5903, (-0.001738802028), 0.6496438471⟩
def l2_4 : Row := ⟨231.0939218, 0.00330085781, 11254.62973, 1358971745.0, (-0.003799336284), 0.5912250393⟩
def l2_5 : Row := ⟨270.1596343, 0.003087384582, 16449.66023, 22988365.05, 0.01540222312, 0.5933221854⟩
def l2_6 : Row := ⟨319.8354096, 0.002586831658, 24720.68288, 491344620.2, 0.02379475351, 0.5791650771⟩
def l2_7 : Row := ⟨392.8927006, 0.001289338532, 35898.49936, 7621654801000000.0, 0.02621067301, 0.4765952004⟩
theorem wl2_0_1 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 123527820 125063726 = true := by decide +kernel
theorem wl2_0_2 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 125063726 126599632 = true := by decide +kernel
theorem wl2_0_3 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 126599632 128135538 = true := by decide +kernel
theorem wl2_0_4 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 128135538 129671445 = true := by decide +kernel
theorem wl2_0_5 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 129671445 131207351 = true := by decide +kernel
theorem wl2_0_6 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 131207351 132743257 = true := by decide +kernel
theorem wl2_0_7 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 132743257 134279163 = true := by decide +kernel
theorem wl2_0_8 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 134279163 135815070 = true := by decide +kernel
theorem wl2_0_9 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 135815070 137350976 = true := by decide +kernel
theorem wl2_0_10 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 137350976 138886882 = true := by decide +kernel
theorem wl2_0_11 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n .l (.n .l .l)) 138886882 139654835 = true := by decide +kernel
theorem wl2_0_12 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) .l) 139654835 140422788 = true := by decide +kernel
theorem wl2_0_13 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 140422788 141190741 = true := by decide +kernel
theorem wl2_0_14 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 141190741 141958695 = true := by decide +kernel
theorem wl2_0_15 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 141958695 142726648 = true := by decide +kernel
theorem wl2_0_16 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 142726648 143494601 = true := by decide +kernel
theorem wl2_0_17 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 143494601 144262554 = true := by decide +kernel
theorem wl2_0_18 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n .l .l) 144262554 144646531 = true := by decide +kernel
theorem wl2_0_19 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n .l (.n .l .l)) 144646531 145030508 = true := by decide +kernel
theorem wl2_0_20 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 145030508 145414484 = true := by decide +kernel
theorem wl2_0_21 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n .l .l) 145414484 145798461 = true := by decide +kernel
theorem wl2_0_22 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n .l (.n .l .l)) 145798461 146182437 = true := by decide +kernel
theorem wl2_0_23 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 146182437 146566414 = true := by decide +kernel
theorem wl2_0_24 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 146566414 146950390 = true := by decide +kernel
theorem wl2_0_25 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 146950390 147334367 = true := by decide +kernel
theorem wl2_0_26 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 147334367 147718344 = true := by decide +kernel
theorem wl2_0_27 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 147718344 147910332 = true := by decide +kernel
theorem wl2_0_28 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_0 0 (.n (.n .l .l) (.n .l .l)) 147910332 148102321 = true := by decide +kernel
theorem vl2_0 : rowOK (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ (13/100) (4/25) 0 l2_0 = true :=
  rowOK_of_tree (Q1 := 123527820) (Q2 := 148102321) (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 135815070) (by decide +kernel) (partsT_node (m := 129671445) (by decide +kernel) (partsT_node (m := 126599632) (by decide +kernel) (partsT_node (m := 125063726) (by decide +kernel) wl2_0_1 wl2_0_2) (partsT_node (m := 128135538) (by decide +kernel) wl2_0_3 wl2_0_4)) (partsT_node (m := 132743257) (by decide +kernel) (partsT_node (m := 131207351) (by decide +kernel) wl2_0_5 wl2_0_6) (partsT_node (m := 134279163) (by decide +kernel) wl2_0_7 wl2_0_8))) (partsT_node (m := 141958695) (by decide +kernel) (partsT_node (m := 138886882) (by decide +kernel) (partsT_node (m := 137350976) (by decide +kernel) wl2_0_9 wl2_0_10) (partsT_node (m := 140422788) (by decide +kernel) (partsT_node (m := 139654835) (by decide +kernel) wl2_0_11 wl2_0_12) (partsT_node (m := 141190741) (by decide +kernel) wl2_0_13 wl2_0_14))) (partsT_node (m := 145030508) (by decide +kernel) (partsT_node (m := 143494601) (by decide +kernel) (partsT_node (m := 142726648) (by decide +kernel) wl2_0_15 wl2_0_16) (partsT_node (m := 144262554) (by decide +kernel) wl2_0_17 (partsT_node (m := 144646531) (by decide +kernel) wl2_0_18 wl2_0_19))) (partsT_node (m := 146566414) (by decide +kernel) (partsT_node (m := 145798461) (by decide +kernel) (partsT_node (m := 145414484) (by decide +kernel) wl2_0_20 wl2_0_21) (partsT_node (m := 146182437) (by decide +kernel) wl2_0_22 wl2_0_23)) (partsT_node (m := 147334367) (by decide +kernel) (partsT_node (m := 146950390) (by decide +kernel) wl2_0_24 wl2_0_25) (partsT_node (m := 147718344) (by decide +kernel) wl2_0_26 (partsT_node (m := 147910332) (by decide +kernel) wl2_0_27 wl2_0_28)))))))
theorem wl2_1_1 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_1 l2_0.Xb (.n (.n .l .l) .l) 123527820 125063726 = true := by decide +kernel
theorem wl2_1_2 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_1 l2_0.Xb (.n .l .l) 125063726 126599632 = true := by decide +kernel
theorem wl2_1_3 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_1 l2_0.Xb (.n (.n .l .l) .l) 126599632 129671445 = true := by decide +kernel
theorem wl2_1_4 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_1 l2_0.Xb (.n (.n .l .l) (.n .l .l)) 129671445 135815070 = true := by decide +kernel
theorem wl2_1_5 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_1 l2_0.Xb (.n (.n .l .l) (.n .l .l)) 135815070 141958695 = true := by decide +kernel
theorem wl2_1_6 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_1 l2_0.Xb (.n .l (.n .l .l)) 141958695 145030508 = true := by decide +kernel
theorem wl2_1_7 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_1 l2_0.Xb (.n .l .l) 145030508 146566414 = true := by decide +kernel
theorem wl2_1_8 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_1 l2_0.Xb (.n .l .l) 146566414 147334367 = true := by decide +kernel
theorem wl2_1_9 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_1 l2_0.Xb (.n .l (.n .l .l)) 147334367 148102321 = true := by decide +kernel
theorem vl2_1 : rowOK (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ (13/100) (4/25) l2_0.Xb l2_1 = true :=
  rowOK_of_tree (Q1 := 123527820) (Q2 := 148102321) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 135815070) (by decide +kernel) (partsT_node (m := 129671445) (by decide +kernel) (partsT_node (m := 126599632) (by decide +kernel) (partsT_node (m := 125063726) (by decide +kernel) wl2_1_1 wl2_1_2) wl2_1_3) wl2_1_4) (partsT_node (m := 141958695) (by decide +kernel) wl2_1_5 (partsT_node (m := 145030508) (by decide +kernel) wl2_1_6 (partsT_node (m := 146566414) (by decide +kernel) wl2_1_7 (partsT_node (m := 147334367) (by decide +kernel) wl2_1_8 wl2_1_9)))))
theorem wl2_2_1 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_2 l2_1.Xb (.n (.n (.n .l .l) .l) .l) 123527820 123719808 = true := by decide +kernel
theorem wl2_2_2 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_2 l2_1.Xb .l 123719808 123911796 = true := by decide +kernel
theorem wl2_2_3 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_2 l2_1.Xb (.n .l .l) 123911796 124295773 = true := by decide +kernel
theorem wl2_2_4 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_2 l2_1.Xb (.n .l .l) 124295773 125063726 = true := by decide +kernel
theorem wl2_2_5 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_2 l2_1.Xb (.n .l .l) 125063726 126599632 = true := by decide +kernel
theorem wl2_2_6 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_2 l2_1.Xb (.n .l .l) 126599632 129671445 = true := by decide +kernel
theorem wl2_2_7 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_2 l2_1.Xb (.n (.n .l .l) (.n .l .l)) 129671445 135815070 = true := by decide +kernel
theorem wl2_2_8 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_2 l2_1.Xb (.n .l .l) 135815070 138886882 = true := by decide +kernel
theorem wl2_2_9 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_2 l2_1.Xb (.n .l (.n .l .l)) 138886882 141958695 = true := by decide +kernel
theorem wl2_2_10 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_2 l2_1.Xb (.n (.n .l .l) (.n .l .l)) 141958695 145030508 = true := by decide +kernel
theorem wl2_2_11 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_2 l2_1.Xb (.n .l (.n .l .l)) 145030508 146566414 = true := by decide +kernel
theorem wl2_2_12 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_2 l2_1.Xb (.n .l .l) 146566414 147334367 = true := by decide +kernel
theorem wl2_2_13 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_2 l2_1.Xb (.n .l (.n .l .l)) 147334367 148102321 = true := by decide +kernel
theorem vl2_2 : rowOK (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ (13/100) (4/25) l2_1.Xb l2_2 = true :=
  rowOK_of_tree (Q1 := 123527820) (Q2 := 148102321) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .l .l) .l) .l) .l) (.n .l .l)) (.n .l .l)) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 135815070) (by decide +kernel) (partsT_node (m := 129671445) (by decide +kernel) (partsT_node (m := 126599632) (by decide +kernel) (partsT_node (m := 125063726) (by decide +kernel) (partsT_node (m := 124295773) (by decide +kernel) (partsT_node (m := 123911796) (by decide +kernel) (partsT_node (m := 123719808) (by decide +kernel) wl2_2_1 wl2_2_2) wl2_2_3) wl2_2_4) wl2_2_5) wl2_2_6) wl2_2_7) (partsT_node (m := 141958695) (by decide +kernel) (partsT_node (m := 138886882) (by decide +kernel) wl2_2_8 wl2_2_9) (partsT_node (m := 145030508) (by decide +kernel) wl2_2_10 (partsT_node (m := 146566414) (by decide +kernel) wl2_2_11 (partsT_node (m := 147334367) (by decide +kernel) wl2_2_12 wl2_2_13)))))
theorem wl2_3_1 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_3 l2_2.Xb (.n (.n (.n .l .l) .l) .l) 123527820 123719808 = true := by decide +kernel
theorem wl2_3_2 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_3 l2_2.Xb .l 123719808 123911796 = true := by decide +kernel
theorem wl2_3_3 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_3 l2_2.Xb .l 123911796 124295773 = true := by decide +kernel
theorem wl2_3_4 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_3 l2_2.Xb (.n .l .l) 124295773 125063726 = true := by decide +kernel
theorem wl2_3_5 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_3 l2_2.Xb (.n .l .l) 125063726 126599632 = true := by decide +kernel
theorem wl2_3_6 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_3 l2_2.Xb (.n (.n .l .l) .l) 126599632 129671445 = true := by decide +kernel
theorem wl2_3_7 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_3 l2_2.Xb (.n (.n .l .l) (.n .l .l)) 129671445 135815070 = true := by decide +kernel
theorem wl2_3_8 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_3 l2_2.Xb (.n (.n .l .l) (.n .l .l)) 135815070 141958695 = true := by decide +kernel
theorem wl2_3_9 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_3 l2_2.Xb (.n (.n .l .l) (.n .l .l)) 141958695 145030508 = true := by decide +kernel
theorem wl2_3_10 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_3 l2_2.Xb (.n .l .l) 145030508 146566414 = true := by decide +kernel
theorem wl2_3_11 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_3 l2_2.Xb (.n .l .l) 146566414 147334367 = true := by decide +kernel
theorem wl2_3_12 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_3 l2_2.Xb (.n .l (.n .l .l)) 147334367 148102321 = true := by decide +kernel
theorem vl2_3 : rowOK (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ (13/100) (4/25) l2_2.Xb l2_3 = true :=
  rowOK_of_tree (Q1 := 123527820) (Q2 := 148102321) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .l .l) .l) .l) .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 135815070) (by decide +kernel) (partsT_node (m := 129671445) (by decide +kernel) (partsT_node (m := 126599632) (by decide +kernel) (partsT_node (m := 125063726) (by decide +kernel) (partsT_node (m := 124295773) (by decide +kernel) (partsT_node (m := 123911796) (by decide +kernel) (partsT_node (m := 123719808) (by decide +kernel) wl2_3_1 wl2_3_2) wl2_3_3) wl2_3_4) wl2_3_5) wl2_3_6) wl2_3_7) (partsT_node (m := 141958695) (by decide +kernel) wl2_3_8 (partsT_node (m := 145030508) (by decide +kernel) wl2_3_9 (partsT_node (m := 146566414) (by decide +kernel) wl2_3_10 (partsT_node (m := 147334367) (by decide +kernel) wl2_3_11 wl2_3_12)))))
theorem wl2_4_1 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_4 l2_3.Xb (.n (.n .l .l) .l) 123527820 124295773 = true := by decide +kernel
theorem wl2_4_2 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_4 l2_3.Xb (.n .l .l) 124295773 125063726 = true := by decide +kernel
theorem wl2_4_3 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_4 l2_3.Xb (.n .l .l) 125063726 126599632 = true := by decide +kernel
theorem wl2_4_4 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_4 l2_3.Xb (.n (.n .l .l) .l) 126599632 129671445 = true := by decide +kernel
theorem wl2_4_5 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_4 l2_3.Xb (.n (.n .l .l) (.n .l .l)) 129671445 135815070 = true := by decide +kernel
theorem wl2_4_6 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_4 l2_3.Xb (.n .l .l) 135815070 138886882 = true := by decide +kernel
theorem wl2_4_7 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_4 l2_3.Xb (.n .l (.n .l .l)) 138886882 141958695 = true := by decide +kernel
theorem wl2_4_8 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_4 l2_3.Xb (.n (.n .l .l) (.n .l .l)) 141958695 145030508 = true := by decide +kernel
theorem wl2_4_9 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_4 l2_3.Xb (.n .l .l) 145030508 146566414 = true := by decide +kernel
theorem wl2_4_10 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_4 l2_3.Xb (.n .l .l) 146566414 147334367 = true := by decide +kernel
theorem wl2_4_11 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_4 l2_3.Xb (.n .l .l) 147334367 147718344 = true := by decide +kernel
theorem wl2_4_12 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_4 l2_3.Xb (.n .l (.n .l .l)) 147718344 148102321 = true := by decide +kernel
theorem vl2_4 : rowOK (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ (13/100) (4/25) l2_3.Xb l2_4 = true :=
  rowOK_of_tree (Q1 := 123527820) (Q2 := 148102321) (.n (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 135815070) (by decide +kernel) (partsT_node (m := 129671445) (by decide +kernel) (partsT_node (m := 126599632) (by decide +kernel) (partsT_node (m := 125063726) (by decide +kernel) (partsT_node (m := 124295773) (by decide +kernel) wl2_4_1 wl2_4_2) wl2_4_3) wl2_4_4) wl2_4_5) (partsT_node (m := 141958695) (by decide +kernel) (partsT_node (m := 138886882) (by decide +kernel) wl2_4_6 wl2_4_7) (partsT_node (m := 145030508) (by decide +kernel) wl2_4_8 (partsT_node (m := 146566414) (by decide +kernel) wl2_4_9 (partsT_node (m := 147334367) (by decide +kernel) wl2_4_10 (partsT_node (m := 147718344) (by decide +kernel) wl2_4_11 wl2_4_12))))))
theorem wl2_5_1 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_5 l2_4.Xb (.n (.n (.n .l .l) .l) .l) 123527820 123911796 = true := by decide +kernel
theorem wl2_5_2 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_5 l2_4.Xb (.n .l .l) 123911796 124295773 = true := by decide +kernel
theorem wl2_5_3 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_5 l2_4.Xb (.n .l .l) 124295773 125063726 = true := by decide +kernel
theorem wl2_5_4 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_5 l2_4.Xb (.n .l .l) 125063726 126599632 = true := by decide +kernel
theorem wl2_5_5 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_5 l2_4.Xb (.n (.n .l .l) (.n .l .l)) 126599632 129671445 = true := by decide +kernel
theorem wl2_5_6 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_5 l2_4.Xb (.n (.n .l .l) (.n .l .l)) 129671445 132743257 = true := by decide +kernel
theorem wl2_5_7 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_5 l2_4.Xb (.n (.n .l .l) (.n .l .l)) 132743257 135815070 = true := by decide +kernel
theorem wl2_5_8 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_5 l2_4.Xb (.n (.n .l .l) (.n .l .l)) 135815070 138886882 = true := by decide +kernel
theorem wl2_5_9 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_5 l2_4.Xb (.n (.n .l .l) (.n .l .l)) 138886882 141958695 = true := by decide +kernel
theorem wl2_5_10 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_5 l2_4.Xb (.n (.n .l .l) (.n .l .l)) 141958695 145030508 = true := by decide +kernel
theorem wl2_5_11 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_5 l2_4.Xb (.n .l (.n .l .l)) 145030508 146566414 = true := by decide +kernel
theorem wl2_5_12 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_5 l2_4.Xb (.n .l .l) 146566414 147334367 = true := by decide +kernel
theorem wl2_5_13 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_5 l2_4.Xb (.n .l (.n .l .l)) 147334367 148102321 = true := by decide +kernel
theorem vl2_5 : rowOK (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ (13/100) (4/25) l2_4.Xb l2_5 = true :=
  rowOK_of_tree (Q1 := 123527820) (Q2 := 148102321) (.n (.n (.n (.n (.n (.n (.n (.n (.n .l .l) .l) .l) (.n .l .l)) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 135815070) (by decide +kernel) (partsT_node (m := 129671445) (by decide +kernel) (partsT_node (m := 126599632) (by decide +kernel) (partsT_node (m := 125063726) (by decide +kernel) (partsT_node (m := 124295773) (by decide +kernel) (partsT_node (m := 123911796) (by decide +kernel) wl2_5_1 wl2_5_2) wl2_5_3) wl2_5_4) wl2_5_5) (partsT_node (m := 132743257) (by decide +kernel) wl2_5_6 wl2_5_7)) (partsT_node (m := 141958695) (by decide +kernel) (partsT_node (m := 138886882) (by decide +kernel) wl2_5_8 wl2_5_9) (partsT_node (m := 145030508) (by decide +kernel) wl2_5_10 (partsT_node (m := 146566414) (by decide +kernel) wl2_5_11 (partsT_node (m := 147334367) (by decide +kernel) wl2_5_12 wl2_5_13)))))
theorem wl2_6_1 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_6 l2_5.Xb (.n (.n (.n .l .l) .l) .l) 123527820 123911796 = true := by decide +kernel
theorem wl2_6_2 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_6 l2_5.Xb .l 123911796 124295773 = true := by decide +kernel
theorem wl2_6_3 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_6 l2_5.Xb (.n .l .l) 124295773 125063726 = true := by decide +kernel
theorem wl2_6_4 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_6 l2_5.Xb (.n .l .l) 125063726 126599632 = true := by decide +kernel
theorem wl2_6_5 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_6 l2_5.Xb (.n (.n .l .l) (.n .l .l)) 126599632 129671445 = true := by decide +kernel
theorem wl2_6_6 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_6 l2_5.Xb (.n (.n .l .l) (.n .l .l)) 129671445 132743257 = true := by decide +kernel
theorem wl2_6_7 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_6 l2_5.Xb (.n (.n .l .l) (.n .l .l)) 132743257 135815070 = true := by decide +kernel
theorem wl2_6_8 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_6 l2_5.Xb (.n (.n .l .l) (.n .l .l)) 135815070 138886882 = true := by decide +kernel
theorem wl2_6_9 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_6 l2_5.Xb (.n (.n .l .l) (.n .l .l)) 138886882 141958695 = true := by decide +kernel
theorem wl2_6_10 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_6 l2_5.Xb (.n (.n .l .l) (.n .l .l)) 141958695 145030508 = true := by decide +kernel
theorem wl2_6_11 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_6 l2_5.Xb (.n .l (.n .l .l)) 145030508 146566414 = true := by decide +kernel
theorem wl2_6_12 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_6 l2_5.Xb (.n .l .l) 146566414 147334367 = true := by decide +kernel
theorem wl2_6_13 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_6 l2_5.Xb (.n .l (.n .l .l)) 147334367 148102321 = true := by decide +kernel
theorem vl2_6 : rowOK (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ (13/100) (4/25) l2_5.Xb l2_6 = true :=
  rowOK_of_tree (Q1 := 123527820) (Q2 := 148102321) (.n (.n (.n (.n (.n (.n (.n (.n (.n .l .l) .l) .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 135815070) (by decide +kernel) (partsT_node (m := 129671445) (by decide +kernel) (partsT_node (m := 126599632) (by decide +kernel) (partsT_node (m := 125063726) (by decide +kernel) (partsT_node (m := 124295773) (by decide +kernel) (partsT_node (m := 123911796) (by decide +kernel) wl2_6_1 wl2_6_2) wl2_6_3) wl2_6_4) wl2_6_5) (partsT_node (m := 132743257) (by decide +kernel) wl2_6_6 wl2_6_7)) (partsT_node (m := 141958695) (by decide +kernel) (partsT_node (m := 138886882) (by decide +kernel) wl2_6_8 wl2_6_9) (partsT_node (m := 145030508) (by decide +kernel) wl2_6_10 (partsT_node (m := 146566414) (by decide +kernel) wl2_6_11 (partsT_node (m := 147334367) (by decide +kernel) wl2_6_12 wl2_6_13)))))
theorem wl2_7_1 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_7 l2_6.Xb (.n (.n .l .l) .l) 123527820 124295773 = true := by decide +kernel
theorem wl2_7_2 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_7 l2_6.Xb (.n .l .l) 124295773 125063726 = true := by decide +kernel
theorem wl2_7_3 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_7 l2_6.Xb (.n .l .l) 125063726 126599632 = true := by decide +kernel
theorem wl2_7_4 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_7 l2_6.Xb (.n (.n .l .l) (.n .l .l)) 126599632 129671445 = true := by decide +kernel
theorem wl2_7_5 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_7 l2_6.Xb (.n (.n .l .l) (.n .l .l)) 129671445 135815070 = true := by decide +kernel
theorem wl2_7_6 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_7 l2_6.Xb (.n (.n .l .l) (.n .l .l)) 135815070 141958695 = true := by decide +kernel
theorem wl2_7_7 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_7 l2_6.Xb (.n (.n .l .l) (.n .l .l)) 141958695 145030508 = true := by decide +kernel
theorem wl2_7_8 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_7 l2_6.Xb (.n .l .l) 145030508 146566414 = true := by decide +kernel
theorem wl2_7_9 : partsT (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ l2_7 l2_6.Xb (.n .l (.n .l .l)) 146566414 148102321 = true := by decide +kernel
theorem vl2_7 : rowOK (sep (21471/25000) (1)) ⟨155151/10000, 0, 40⟩ (13/100) (4/25) l2_6.Xb l2_7 = true :=
  rowOK_of_tree (Q1 := 123527820) (Q2 := 148102321) (.n (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 135815070) (by decide +kernel) (partsT_node (m := 129671445) (by decide +kernel) (partsT_node (m := 126599632) (by decide +kernel) (partsT_node (m := 125063726) (by decide +kernel) (partsT_node (m := 124295773) (by decide +kernel) wl2_7_1 wl2_7_2) wl2_7_3) wl2_7_4) wl2_7_5) (partsT_node (m := 141958695) (by decide +kernel) wl2_7_6 (partsT_node (m := 145030508) (by decide +kernel) wl2_7_7 (partsT_node (m := 146566414) (by decide +kernel) wl2_7_8 wl2_7_9))))
def l2 : Block := ⟨13/100, 4/25, ⟨155151/10000, 0, 40⟩, sep (21471/25000) (1), [l2_0, l2_1, l2_2, l2_3, l2_4, l2_5, l2_6, l2_7]⟩
theorem ok_l2 : l2.ok = true :=
  block_ok (by decide +kernel) (rows_cons vl2_0 (rows_cons vl2_1 (rows_cons vl2_2 (rows_cons vl2_3 (rows_cons vl2_4 (rows_cons vl2_5 (rows_cons vl2_6 (rows_cons vl2_7 ((rows_end (by decide +kernel)))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_l2

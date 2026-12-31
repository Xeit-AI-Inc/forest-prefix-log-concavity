import FPL.Rows.High.Check
/-! Low activities: separate budgets, using the same checker as the high rows.
S is claimed, not established. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace FPL.Rows.High

def l3_0 : Row := ⟨81.20720307, 0.004112716186, 1187.677094, 18676.6928, (-0.009006243512), 0.4914431885⟩
def l3_1 : Row := ⟨92.06211723, 0.006781515841, 1670.840268, 30898.24853, (-0.03911913534), 0.5072811407⟩
def l3_2 : Row := ⟨106.1747202, 0.007682361011, 2256.52514, 109887.7267, (-0.008194775601), 0.6089875011⟩
def l3_3 : Row := ⟨125.5390437, 0.005199311463, 3418.907945, 1048508.501, (-0.01412707681), 0.4944806807⟩
def l3_4 : Row := ⟨151.728281, 0.004068581846, 5292.502415, 14661291.39, (-0.008511000034), 0.4746993057⟩
def l3_5 : Row := ⟨187.0194197, 0.004387848958, 8514.276371, 110321169.1, 0.03817648574, 0.5929226099⟩
def l3_6 : Row := ⟨234.293482, 0.00308796632, 14596.20511, 35244967240.0, 0.03059508076, 0.548196515⟩
def l3_7 : Row := ⟨298.8488973, 0.002631265243, 25596.05974, 2348136530000.0, 0.05600162373, 0.6569360352⟩
def l3_8 : Row := ⟨336.4003364, 0.001838962184, 37056.71213, 555042466200000000, 0.001747419239, 0.5657794694⟩
theorem wl3_0_1 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 148102320 148831552 = true := by decide +kernel
theorem wl3_0_2 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n .l .l) 148831552 149560785 = true := by decide +kernel
theorem wl3_0_3 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n .l (.n .l .l)) 149560785 150290018 = true := by decide +kernel
theorem wl3_0_4 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 150290018 151019251 = true := by decide +kernel
theorem wl3_0_5 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 151019251 152477716 = true := by decide +kernel
theorem wl3_0_6 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 152477716 153936182 = true := by decide +kernel
theorem wl3_0_7 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 153936182 155394647 = true := by decide +kernel
theorem wl3_0_8 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 155394647 156853113 = true := by decide +kernel
theorem wl3_0_9 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 156853113 158311579 = true := by decide +kernel
theorem wl3_0_10 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 158311579 159770045 = true := by decide +kernel
theorem wl3_0_11 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 159770045 161228510 = true := by decide +kernel
theorem wl3_0_12 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 161228510 162686976 = true := by decide +kernel
theorem wl3_0_13 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 162686976 164145442 = true := by decide +kernel
theorem wl3_0_14 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 164145442 165603908 = true := by decide +kernel
theorem wl3_0_15 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 165603908 167062373 = true := by decide +kernel
theorem wl3_0_16 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n .l .l) 167062373 167791606 = true := by decide +kernel
theorem wl3_0_17 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n .l (.n .l .l)) 167791606 168520839 = true := by decide +kernel
theorem wl3_0_18 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 168520839 169250072 = true := by decide +kernel
theorem wl3_0_19 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) .l) 169250072 169979305 = true := by decide +kernel
theorem wl3_0_20 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 169979305 170708538 = true := by decide +kernel
theorem wl3_0_21 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_0 0 (.n (.n .l .l) (.n .l .l)) 170708538 171437771 = true := by decide +kernel
theorem vl3_0 : rowOK (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ (4/25) (19/100) 0 l3_0 = true :=
  rowOK_of_tree (Q1 := 148102320) (Q2 := 171437771) (.n (.n (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))) (.n (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 159770045) (by decide +kernel) (partsT_node (m := 153936182) (by decide +kernel) (partsT_node (m := 151019251) (by decide +kernel) (partsT_node (m := 149560785) (by decide +kernel) (partsT_node (m := 148831552) (by decide +kernel) wl3_0_1 wl3_0_2) (partsT_node (m := 150290018) (by decide +kernel) wl3_0_3 wl3_0_4)) (partsT_node (m := 152477716) (by decide +kernel) wl3_0_5 wl3_0_6)) (partsT_node (m := 156853113) (by decide +kernel) (partsT_node (m := 155394647) (by decide +kernel) wl3_0_7 wl3_0_8) (partsT_node (m := 158311579) (by decide +kernel) wl3_0_9 wl3_0_10))) (partsT_node (m := 165603908) (by decide +kernel) (partsT_node (m := 162686976) (by decide +kernel) (partsT_node (m := 161228510) (by decide +kernel) wl3_0_11 wl3_0_12) (partsT_node (m := 164145442) (by decide +kernel) wl3_0_13 wl3_0_14)) (partsT_node (m := 168520839) (by decide +kernel) (partsT_node (m := 167062373) (by decide +kernel) wl3_0_15 (partsT_node (m := 167791606) (by decide +kernel) wl3_0_16 wl3_0_17)) (partsT_node (m := 169979305) (by decide +kernel) (partsT_node (m := 169250072) (by decide +kernel) wl3_0_18 wl3_0_19) (partsT_node (m := 170708538) (by decide +kernel) wl3_0_20 wl3_0_21)))))
theorem wl3_1_1 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_1 l3_0.Xb (.n (.n .l .l) .l) 148102320 149560785 = true := by decide +kernel
theorem wl3_1_2 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_1 l3_0.Xb (.n .l .l) 149560785 151019251 = true := by decide +kernel
theorem wl3_1_3 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_1 l3_0.Xb (.n .l .l) 151019251 153936182 = true := by decide +kernel
theorem wl3_1_4 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_1 l3_0.Xb (.n (.n .l .l) (.n .l .l)) 153936182 159770045 = true := by decide +kernel
theorem wl3_1_5 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_1 l3_0.Xb (.n (.n .l .l) (.n .l .l)) 159770045 165603908 = true := by decide +kernel
theorem wl3_1_6 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_1 l3_0.Xb (.n .l (.n .l .l)) 165603908 168520839 = true := by decide +kernel
theorem wl3_1_7 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_1 l3_0.Xb (.n .l .l) 168520839 169979305 = true := by decide +kernel
theorem wl3_1_8 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_1 l3_0.Xb (.n .l (.n .l .l)) 169979305 171437771 = true := by decide +kernel
theorem vl3_1 : rowOK (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ (4/25) (19/100) l3_0.Xb l3_1 = true :=
  rowOK_of_tree (Q1 := 148102320) (Q2 := 171437771) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 159770045) (by decide +kernel) (partsT_node (m := 153936182) (by decide +kernel) (partsT_node (m := 151019251) (by decide +kernel) (partsT_node (m := 149560785) (by decide +kernel) wl3_1_1 wl3_1_2) wl3_1_3) wl3_1_4) (partsT_node (m := 165603908) (by decide +kernel) wl3_1_5 (partsT_node (m := 168520839) (by decide +kernel) wl3_1_6 (partsT_node (m := 169979305) (by decide +kernel) wl3_1_7 wl3_1_8))))
theorem wl3_2_1 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_2 l3_1.Xb (.n (.n .l .l) .l) 148102320 151019251 = true := by decide +kernel
theorem wl3_2_2 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_2 l3_1.Xb (.n .l .l) 151019251 153936182 = true := by decide +kernel
theorem wl3_2_3 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_2 l3_1.Xb (.n (.n .l .l) (.n .l .l)) 153936182 159770045 = true := by decide +kernel
theorem wl3_2_4 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_2 l3_1.Xb (.n (.n .l .l) (.n .l .l)) 159770045 165603908 = true := by decide +kernel
theorem wl3_2_5 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_2 l3_1.Xb (.n .l (.n .l .l)) 165603908 168520839 = true := by decide +kernel
theorem wl3_2_6 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_2 l3_1.Xb (.n .l .l) 168520839 169979305 = true := by decide +kernel
theorem wl3_2_7 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_2 l3_1.Xb (.n .l (.n .l .l)) 169979305 171437771 = true := by decide +kernel
theorem vl3_2 : rowOK (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ (4/25) (19/100) l3_1.Xb l3_2 = true :=
  rowOK_of_tree (Q1 := 148102320) (Q2 := 171437771) (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 159770045) (by decide +kernel) (partsT_node (m := 153936182) (by decide +kernel) (partsT_node (m := 151019251) (by decide +kernel) wl3_2_1 wl3_2_2) wl3_2_3) (partsT_node (m := 165603908) (by decide +kernel) wl3_2_4 (partsT_node (m := 168520839) (by decide +kernel) wl3_2_5 (partsT_node (m := 169979305) (by decide +kernel) wl3_2_6 wl3_2_7))))
theorem wl3_3_1 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_3 l3_2.Xb (.n (.n .l .l) .l) 148102320 149560785 = true := by decide +kernel
theorem wl3_3_2 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_3 l3_2.Xb (.n .l .l) 149560785 151019251 = true := by decide +kernel
theorem wl3_3_3 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_3 l3_2.Xb (.n (.n .l .l) .l) 151019251 153936182 = true := by decide +kernel
theorem wl3_3_4 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_3 l3_2.Xb (.n (.n .l .l) (.n .l .l)) 153936182 159770045 = true := by decide +kernel
theorem wl3_3_5 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_3 l3_2.Xb (.n (.n .l .l) (.n .l .l)) 159770045 165603908 = true := by decide +kernel
theorem wl3_3_6 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_3 l3_2.Xb (.n .l .l) 165603908 168520839 = true := by decide +kernel
theorem wl3_3_7 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_3 l3_2.Xb (.n .l .l) 168520839 169979305 = true := by decide +kernel
theorem wl3_3_8 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_3 l3_2.Xb (.n .l (.n .l .l)) 169979305 171437771 = true := by decide +kernel
theorem vl3_3 : rowOK (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ (4/25) (19/100) l3_2.Xb l3_3 = true :=
  rowOK_of_tree (Q1 := 148102320) (Q2 := 171437771) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 159770045) (by decide +kernel) (partsT_node (m := 153936182) (by decide +kernel) (partsT_node (m := 151019251) (by decide +kernel) (partsT_node (m := 149560785) (by decide +kernel) wl3_3_1 wl3_3_2) wl3_3_3) wl3_3_4) (partsT_node (m := 165603908) (by decide +kernel) wl3_3_5 (partsT_node (m := 168520839) (by decide +kernel) wl3_3_6 (partsT_node (m := 169979305) (by decide +kernel) wl3_3_7 wl3_3_8))))
theorem wl3_4_1 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_4 l3_3.Xb (.n (.n .l .l) .l) 148102320 149560785 = true := by decide +kernel
theorem wl3_4_2 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_4 l3_3.Xb (.n .l .l) 149560785 151019251 = true := by decide +kernel
theorem wl3_4_3 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_4 l3_3.Xb (.n (.n .l .l) .l) 151019251 153936182 = true := by decide +kernel
theorem wl3_4_4 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_4 l3_3.Xb (.n (.n .l .l) (.n .l .l)) 153936182 159770045 = true := by decide +kernel
theorem wl3_4_5 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_4 l3_3.Xb (.n (.n .l .l) (.n .l .l)) 159770045 165603908 = true := by decide +kernel
theorem wl3_4_6 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_4 l3_3.Xb (.n .l (.n .l .l)) 165603908 168520839 = true := by decide +kernel
theorem wl3_4_7 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_4 l3_3.Xb (.n .l .l) 168520839 169979305 = true := by decide +kernel
theorem wl3_4_8 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_4 l3_3.Xb (.n .l .l) 169979305 170708538 = true := by decide +kernel
theorem wl3_4_9 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_4 l3_3.Xb (.n .l (.n .l .l)) 170708538 171437771 = true := by decide +kernel
theorem vl3_4 : rowOK (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ (4/25) (19/100) l3_3.Xb l3_4 = true :=
  rowOK_of_tree (Q1 := 148102320) (Q2 := 171437771) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 159770045) (by decide +kernel) (partsT_node (m := 153936182) (by decide +kernel) (partsT_node (m := 151019251) (by decide +kernel) (partsT_node (m := 149560785) (by decide +kernel) wl3_4_1 wl3_4_2) wl3_4_3) wl3_4_4) (partsT_node (m := 165603908) (by decide +kernel) wl3_4_5 (partsT_node (m := 168520839) (by decide +kernel) wl3_4_6 (partsT_node (m := 169979305) (by decide +kernel) wl3_4_7 (partsT_node (m := 170708538) (by decide +kernel) wl3_4_8 wl3_4_9)))))
theorem wl3_5_1 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_5 l3_4.Xb (.n (.n (.n .l .l) .l) .l) 148102320 149560785 = true := by decide +kernel
theorem wl3_5_2 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_5 l3_4.Xb (.n .l .l) 149560785 151019251 = true := by decide +kernel
theorem wl3_5_3 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_5 l3_4.Xb (.n .l .l) 151019251 153936182 = true := by decide +kernel
theorem wl3_5_4 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_5 l3_4.Xb (.n (.n .l .l) (.n .l .l)) 153936182 159770045 = true := by decide +kernel
theorem wl3_5_5 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_5 l3_4.Xb (.n (.n .l .l) (.n .l .l)) 159770045 165603908 = true := by decide +kernel
theorem wl3_5_6 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_5 l3_4.Xb (.n (.n .l .l) (.n .l .l)) 165603908 168520839 = true := by decide +kernel
theorem wl3_5_7 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_5 l3_4.Xb (.n .l .l) 168520839 169979305 = true := by decide +kernel
theorem wl3_5_8 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_5 l3_4.Xb (.n .l .l) 169979305 170708538 = true := by decide +kernel
theorem wl3_5_9 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_5 l3_4.Xb (.n .l (.n .l .l)) 170708538 171437771 = true := by decide +kernel
theorem vl3_5 : rowOK (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ (4/25) (19/100) l3_4.Xb l3_5 = true :=
  rowOK_of_tree (Q1 := 148102320) (Q2 := 171437771) (.n (.n (.n (.n (.n (.n (.n .l .l) .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 159770045) (by decide +kernel) (partsT_node (m := 153936182) (by decide +kernel) (partsT_node (m := 151019251) (by decide +kernel) (partsT_node (m := 149560785) (by decide +kernel) wl3_5_1 wl3_5_2) wl3_5_3) wl3_5_4) (partsT_node (m := 165603908) (by decide +kernel) wl3_5_5 (partsT_node (m := 168520839) (by decide +kernel) wl3_5_6 (partsT_node (m := 169979305) (by decide +kernel) wl3_5_7 (partsT_node (m := 170708538) (by decide +kernel) wl3_5_8 wl3_5_9)))))
theorem wl3_6_1 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_6 l3_5.Xb (.n (.n .l .l) .l) 148102320 149560785 = true := by decide +kernel
theorem wl3_6_2 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_6 l3_5.Xb (.n .l .l) 149560785 151019251 = true := by decide +kernel
theorem wl3_6_3 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_6 l3_5.Xb (.n .l .l) 151019251 153936182 = true := by decide +kernel
theorem wl3_6_4 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_6 l3_5.Xb (.n (.n .l .l) (.n .l .l)) 153936182 159770045 = true := by decide +kernel
theorem wl3_6_5 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_6 l3_5.Xb (.n .l .l) 159770045 162686976 = true := by decide +kernel
theorem wl3_6_6 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_6 l3_5.Xb (.n .l (.n .l .l)) 162686976 165603908 = true := by decide +kernel
theorem wl3_6_7 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_6 l3_5.Xb (.n (.n .l .l) (.n .l .l)) 165603908 168520839 = true := by decide +kernel
theorem wl3_6_8 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_6 l3_5.Xb (.n .l .l) 168520839 169979305 = true := by decide +kernel
theorem wl3_6_9 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_6 l3_5.Xb (.n .l .l) 169979305 170708538 = true := by decide +kernel
theorem wl3_6_10 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_6 l3_5.Xb (.n .l (.n .l .l)) 170708538 171437771 = true := by decide +kernel
theorem vl3_6 : rowOK (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ (4/25) (19/100) l3_5.Xb l3_6 = true :=
  rowOK_of_tree (Q1 := 148102320) (Q2 := 171437771) (.n (.n (.n (.n (.n (.n .l .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n (.n .l .l) (.n .l (.n .l .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 159770045) (by decide +kernel) (partsT_node (m := 153936182) (by decide +kernel) (partsT_node (m := 151019251) (by decide +kernel) (partsT_node (m := 149560785) (by decide +kernel) wl3_6_1 wl3_6_2) wl3_6_3) wl3_6_4) (partsT_node (m := 165603908) (by decide +kernel) (partsT_node (m := 162686976) (by decide +kernel) wl3_6_5 wl3_6_6) (partsT_node (m := 168520839) (by decide +kernel) wl3_6_7 (partsT_node (m := 169979305) (by decide +kernel) wl3_6_8 (partsT_node (m := 170708538) (by decide +kernel) wl3_6_9 wl3_6_10)))))
theorem wl3_7_1 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_7 l3_6.Xb (.n (.n (.n .l .l) .l) .l) 148102320 148831552 = true := by decide +kernel
theorem wl3_7_2 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_7 l3_6.Xb (.n .l .l) 148831552 149560785 = true := by decide +kernel
theorem wl3_7_3 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_7 l3_6.Xb (.n .l .l) 149560785 151019251 = true := by decide +kernel
theorem wl3_7_4 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_7 l3_6.Xb (.n (.n .l .l) .l) 151019251 153936182 = true := by decide +kernel
theorem wl3_7_5 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_7 l3_6.Xb (.n (.n .l .l) (.n .l .l)) 153936182 159770045 = true := by decide +kernel
theorem wl3_7_6 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_7 l3_6.Xb (.n .l .l) 159770045 162686976 = true := by decide +kernel
theorem wl3_7_7 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_7 l3_6.Xb (.n .l (.n .l .l)) 162686976 165603908 = true := by decide +kernel
theorem wl3_7_8 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_7 l3_6.Xb (.n (.n .l .l) (.n .l .l)) 165603908 168520839 = true := by decide +kernel
theorem wl3_7_9 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_7 l3_6.Xb (.n .l (.n .l .l)) 168520839 169979305 = true := by decide +kernel
theorem wl3_7_10 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_7 l3_6.Xb (.n .l .l) 169979305 170708538 = true := by decide +kernel
theorem wl3_7_11 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_7 l3_6.Xb (.n .l (.n .l .l)) 170708538 171073154 = true := by decide +kernel
theorem wl3_7_12 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_7 l3_6.Xb (.n (.n .l .l) .l) 171073154 171437771 = true := by decide +kernel
theorem vl3_7 : rowOK (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ (4/25) (19/100) l3_6.Xb l3_7 = true :=
  rowOK_of_tree (Q1 := 148102320) (Q2 := 171437771) (.n (.n (.n (.n (.n (.n (.n (.n .l .l) .l) .l) (.n .l .l)) (.n .l .l)) (.n (.n .l .l) .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l (.n .l .l)) (.n (.n .l .l) (.n (.n .l (.n .l .l)) (.n (.n .l .l) .l))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 159770045) (by decide +kernel) (partsT_node (m := 153936182) (by decide +kernel) (partsT_node (m := 151019251) (by decide +kernel) (partsT_node (m := 149560785) (by decide +kernel) (partsT_node (m := 148831552) (by decide +kernel) wl3_7_1 wl3_7_2) wl3_7_3) wl3_7_4) wl3_7_5) (partsT_node (m := 165603908) (by decide +kernel) (partsT_node (m := 162686976) (by decide +kernel) wl3_7_6 wl3_7_7) (partsT_node (m := 168520839) (by decide +kernel) wl3_7_8 (partsT_node (m := 169979305) (by decide +kernel) wl3_7_9 (partsT_node (m := 170708538) (by decide +kernel) wl3_7_10 (partsT_node (m := 171073154) (by decide +kernel) wl3_7_11 wl3_7_12))))))
theorem wl3_8_1 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_8 l3_7.Xb (.n (.n .l .l) (.n .l .l)) 148102320 153936182 = true := by decide +kernel
theorem wl3_8_2 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_8 l3_7.Xb (.n (.n .l .l) (.n .l .l)) 153936182 159770045 = true := by decide +kernel
theorem wl3_8_3 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_8 l3_7.Xb (.n (.n .l .l) (.n .l .l)) 159770045 165603908 = true := by decide +kernel
theorem wl3_8_4 : partsT (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ l3_8 l3_7.Xb (.n (.n .l .l) (.n .l .l)) 165603908 171437771 = true := by decide +kernel
theorem vl3_8 : rowOK (sep (83787/100000) (1)) ⟨25799/2500, 0, 40⟩ (4/25) (19/100) l3_7.Xb l3_8 = true :=
  rowOK_of_tree (Q1 := 148102320) (Q2 := 171437771) (.n (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l))) (.n (.n (.n .l .l) (.n .l .l)) (.n (.n .l .l) (.n .l .l)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (partsT_node (m := 159770045) (by decide +kernel) (partsT_node (m := 153936182) (by decide +kernel) wl3_8_1 wl3_8_2) (partsT_node (m := 165603908) (by decide +kernel) wl3_8_3 wl3_8_4))
def l3 : Block := ⟨4/25, 19/100, ⟨25799/2500, 0, 40⟩, sep (83787/100000) (1), [l3_0, l3_1, l3_2, l3_3, l3_4, l3_5, l3_6, l3_7, l3_8]⟩
theorem ok_l3 : l3.ok = true :=
  block_ok (by decide +kernel) (rows_cons vl3_0 (rows_cons vl3_1 (rows_cons vl3_2 (rows_cons vl3_3 (rows_cons vl3_4 (rows_cons vl3_5 (rows_cons vl3_6 (rows_cons vl3_7 (rows_cons vl3_8 ((rows_end (by decide +kernel))))))))))))
end FPL.Rows.High
#print axioms FPL.Rows.High.ok_l3

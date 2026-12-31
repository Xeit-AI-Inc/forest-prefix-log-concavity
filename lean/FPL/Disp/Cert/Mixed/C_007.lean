import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 007

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c1a_146 : Iv := ⟨(25/64), (13/32), (66089/100000), (35147/50000), (13643/20000), (94001/100000), (90079/100000), (4601/5000), (51/128)⟩
theorem ok_c1a_146 : okI P14 I_c1a_146 = true := by decide +kernel
theorem w0_c1a_146 : (iP1 P14 I_c1a_146 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_146 : check (.cut 2 .leaf .leaf) (iP1 P14 I_c1a_146 T_c1a) = true := by decide +kernel
theorem w1_c1a_146 : (iP2 P14 I_c1a_146 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_146 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_146 T_c1a) = true := by decide +kernel
theorem w2_c1a_146 : (iP3 P14 I_c1a_146 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_146 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P14 I_c1a_146 T_c1a) = true := by decide +kernel
theorem w3_c1a_146 : (iP4 P14 I_c1a_146 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_146 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P14 I_c1a_146 T_c1a) = true := by decide +kernel
theorem bx_c1a_146 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_146.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_146.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_146 w0_c1a_146 w1_c1a_146 w2_c1a_146 w3_c1a_146 k0_c1a_146 k1_c1a_146 k2_c1a_146 k3_c1a_146 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_147 : Iv := ⟨(13/32), (27/64), (32831/50000), (13977/20000), (67797/100000), (90079/100000), (17261/20000), (88173/100000), (53/128)⟩
theorem ok_c1a_147 : okI P13 I_c1a_147 = true := by decide +kernel
theorem w0_c1a_147 : (iP1 P13 I_c1a_147 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_147 : check (.cut 2 .leaf .leaf) (iP1 P13 I_c1a_147 T_c1a) = true := by decide +kernel
theorem w1_c1a_147 : (iP2 P13 I_c1a_147 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_147 : check .leaf (iP2 P13 I_c1a_147 T_c1a) = true := by decide +kernel
theorem w2_c1a_147 : (iP3 P13 I_c1a_147 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_147 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_c1a_147 T_c1a) = true := by decide +kernel
theorem w3_c1a_147 : (iP4 P13 I_c1a_147 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_147 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_c1a_147 T_c1a) = true := by decide +kernel
theorem bx_c1a_147 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_147.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_147.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_147 w0_c1a_147 w1_c1a_147 w2_c1a_147 w3_c1a_147 k0_c1a_147 k1_c1a_147 k2_c1a_147 k3_c1a_147 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_148 : Iv := ⟨(27/64), (7/16), (67497/100000), (7173/10000), (69637/100000), (17261/20000), (82669/100000), (84469/100000), (55/128)⟩
theorem ok_c1a_148 : okI P13 I_c1a_148 = true := by decide +kernel
theorem w0_c1a_148 : (iP1 P13 I_c1a_148 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_148 : check (.cut 2 .leaf .leaf) (iP1 P13 I_c1a_148 T_c1a) = true := by decide +kernel
theorem w1_c1a_148 : (iP2 P13 I_c1a_148 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_148 : check .leaf (iP2 P13 I_c1a_148 T_c1a) = true := by decide +kernel
theorem w2_c1a_148 : (iP3 P13 I_c1a_148 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_148 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_c1a_148 T_c1a) = true := by decide +kernel
theorem w3_c1a_148 : (iP4 P13 I_c1a_148 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_148 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_c1a_148 T_c1a) = true := by decide +kernel
theorem bx_c1a_148 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_148.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_148.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_148 w0_c1a_148 w1_c1a_148 w2_c1a_148 w3_c1a_148 k0_c1a_148 k1_c1a_148 k2_c1a_148 k3_c1a_148 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_149 : Iv := ⟨(13/32), (27/64), (13601/20000), (72217/100000), (35067/50000), (90079/100000), (17261/20000), (88173/100000), (53/128)⟩
theorem ok_c1a_149 : okI P14 I_c1a_149 = true := by decide +kernel
theorem w0_c1a_149 : (iP1 P14 I_c1a_149 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_149 : check (.cut 2 .leaf .leaf) (iP1 P14 I_c1a_149 T_c1a) = true := by decide +kernel
theorem w1_c1a_149 : (iP2 P14 I_c1a_149 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_149 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_149 T_c1a) = true := by decide +kernel
theorem w2_c1a_149 : (iP3 P14 I_c1a_149 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_149 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P14 I_c1a_149 T_c1a) = true := by decide +kernel
theorem w3_c1a_149 : (iP4 P14 I_c1a_149 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_149 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P14 I_c1a_149 T_c1a) = true := by decide +kernel
theorem bx_c1a_149 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_149.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_149.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_149 w0_c1a_149 w1_c1a_149 w2_c1a_149 w3_c1a_149 k0_c1a_149 k1_c1a_149 k2_c1a_149 k3_c1a_149 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_150 : Iv := ⟨(27/64), (7/16), (13977/20000), (9263/12500), (36009/50000), (17261/20000), (82669/100000), (84469/100000), (55/128)⟩
theorem ok_c1a_150 : okI P14 I_c1a_150 = true := by decide +kernel
theorem w0_c1a_150 : (iP1 P14 I_c1a_150 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_150 : check (.cut 2 .leaf .leaf) (iP1 P14 I_c1a_150 T_c1a) = true := by decide +kernel
theorem w1_c1a_150 : (iP2 P14 I_c1a_150 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_150 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_150 T_c1a) = true := by decide +kernel
theorem w2_c1a_150 : (iP3 P14 I_c1a_150 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_150 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P14 I_c1a_150 T_c1a) = true := by decide +kernel
theorem w3_c1a_150 : (iP4 P14 I_c1a_150 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_150 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P14 I_c1a_150 T_c1a) = true := by decide +kernel
theorem bx_c1a_150 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_150.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_150.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_150 w0_c1a_150 w1_c1a_150 w2_c1a_150 w3_c1a_150 k0_c1a_150 k1_c1a_150 k2_c1a_150 k3_c1a_150 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_151 : Iv := ⟨(7/16), (29/64), (257/400), (17133/25000), (13283/20000), (82669/100000), (79159/100000), (80897/100000), (57/128)⟩
theorem ok_c1a_151 : okI P11 I_c1a_151 = true := by decide +kernel
theorem w0_c1a_151 : (iP1 P11 I_c1a_151 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_151 : check .leaf (iP1 P11 I_c1a_151 T_c1a) = true := by decide +kernel
theorem w1_c1a_151 : (iP2 P11 I_c1a_151 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_151 : check .leaf (iP2 P11 I_c1a_151 T_c1a) = true := by decide +kernel
theorem w2_c1a_151 : (iP3 P11 I_c1a_151 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_151 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P11 I_c1a_151 T_c1a) = true := by decide +kernel
theorem w3_c1a_151 : (iP4 P11 I_c1a_151 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_151 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_c1a_151 T_c1a) = true := by decide +kernel
theorem bx_c1a_151 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_151.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_151.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_151 w0_c1a_151 w1_c1a_151 w2_c1a_151 w3_c1a_151 k0_c1a_151 k1_c1a_151 k2_c1a_151 k3_c1a_151 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_152 : Iv := ⟨(29/64), (15/32), (65929/100000), (17557/25000), (68103/100000), (79159/100000), (75769/100000), (77449/100000), (59/128)⟩
theorem ok_c1a_152 : okI P11 I_c1a_152 = true := by decide +kernel
theorem w0_c1a_152 : (iP1 P11 I_c1a_152 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_152 : check .leaf (iP1 P11 I_c1a_152 T_c1a) = true := by decide +kernel
theorem w1_c1a_152 : (iP2 P11 I_c1a_152 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_152 : check .leaf (iP2 P11 I_c1a_152 T_c1a) = true := by decide +kernel
theorem w2_c1a_152 : (iP3 P11 I_c1a_152 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_152 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P11 I_c1a_152 T_c1a) = true := by decide +kernel
theorem w3_c1a_152 : (iP4 P11 I_c1a_152 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_152 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_c1a_152 T_c1a) = true := by decide +kernel
theorem bx_c1a_152 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_152.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_152.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_152 w0_c1a_152 w1_c1a_152 w2_c1a_152 w3_c1a_152 k0_c1a_152 k1_c1a_152 k2_c1a_152 k3_c1a_152 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_153 : Iv := ⟨(7/16), (29/64), (33403/50000), (17767/25000), (68961/100000), (82669/100000), (79159/100000), (80897/100000), (57/128)⟩
theorem ok_c1a_153 : okI P12 I_c1a_153 = true := by decide +kernel
theorem w0_c1a_153 : (iP1 P12 I_c1a_153 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_153 : check .leaf (iP1 P12 I_c1a_153 T_c1a) = true := by decide +kernel
theorem w1_c1a_153 : (iP2 P12 I_c1a_153 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_153 : check .leaf (iP2 P12 I_c1a_153 T_c1a) = true := by decide +kernel
theorem w2_c1a_153 : (iP3 P12 I_c1a_153 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_153 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P12 I_c1a_153 T_c1a) = true := by decide +kernel
theorem w3_c1a_153 : (iP4 P12 I_c1a_153 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_153 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_c1a_153 T_c1a) = true := by decide +kernel
theorem bx_c1a_153 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_153.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_153.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_153 w0_c1a_153 w1_c1a_153 w2_c1a_153 w3_c1a_153 k0_c1a_153 k1_c1a_153 k2_c1a_153 k3_c1a_153 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_154 : Iv := ⟨(29/64), (15/32), (17133/25000), (72807/100000), (35347/50000), (79159/100000), (75769/100000), (77449/100000), (59/128)⟩
theorem ok_c1a_154 : okI P12 I_c1a_154 = true := by decide +kernel
theorem w0_c1a_154 : (iP1 P12 I_c1a_154 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_154 : check .leaf (iP1 P12 I_c1a_154 T_c1a) = true := by decide +kernel
theorem w1_c1a_154 : (iP2 P12 I_c1a_154 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_154 : check .leaf (iP2 P12 I_c1a_154 T_c1a) = true := by decide +kernel
theorem w2_c1a_154 : (iP3 P12 I_c1a_154 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_154 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P12 I_c1a_154 T_c1a) = true := by decide +kernel
theorem w3_c1a_154 : (iP4 P12 I_c1a_154 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_154 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_c1a_154 T_c1a) = true := by decide +kernel
theorem bx_c1a_154 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_154.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_154.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_154 w0_c1a_154 w1_c1a_154 w2_c1a_154 w3_c1a_154 k0_c1a_154 k1_c1a_154 k2_c1a_154 k3_c1a_154 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_155 : Iv := ⟨(15/32), (31/64), (3379/5000), (8987/12500), (69763/100000), (75769/100000), (7249/10000), (14823/20000), (61/128)⟩
theorem ok_c1a_155 : okI P11 I_c1a_155 = true := by decide +kernel
theorem w0_c1a_155 : (iP1 P11 I_c1a_155 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_155 : check .leaf (iP1 P11 I_c1a_155 T_c1a) = true := by decide +kernel
theorem w1_c1a_155 : (iP2 P11 I_c1a_155 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_155 : check .leaf (iP2 P11 I_c1a_155 T_c1a) = true := by decide +kernel
theorem w2_c1a_155 : (iP3 P11 I_c1a_155 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_155 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P11 I_c1a_155 T_c1a) = true := by decide +kernel
theorem w3_c1a_155 : (iP4 P11 I_c1a_155 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_155 : check (.cut 2 .leaf .leaf) (iP4 P11 I_c1a_155 T_c1a) = true := by decide +kernel
theorem bx_c1a_155 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_155.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_155.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_155 w0_c1a_155 w1_c1a_155 w2_c1a_155 w3_c1a_155 k0_c1a_155 k1_c1a_155 k2_c1a_155 k3_c1a_155 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_156 : Iv := ⟨(31/64), (1/2), (13841/20000), (2298/3125), (14279/20000), (7249/10000), (13863/20000), (70889/100000), (63/128)⟩
theorem ok_c1a_156 : okI P11 I_c1a_156 = true := by decide +kernel
theorem w0_c1a_156 : (iP1 P11 I_c1a_156 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_156 : check .leaf (iP1 P11 I_c1a_156 T_c1a) = true := by decide +kernel
theorem w1_c1a_156 : (iP2 P11 I_c1a_156 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_156 : check .leaf (iP2 P11 I_c1a_156 T_c1a) = true := by decide +kernel
theorem w2_c1a_156 : (iP3 P11 I_c1a_156 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_156 : check (.cut 2 .leaf .leaf) (iP3 P11 I_c1a_156 T_c1a) = true := by decide +kernel
theorem w3_c1a_156 : (iP4 P11 I_c1a_156 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_156 : check (.cut 2 .leaf .leaf) (iP4 P11 I_c1a_156 T_c1a) = true := by decide +kernel
theorem bx_c1a_156 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_156.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_156.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_156 w0_c1a_156 w1_c1a_156 w2_c1a_156 w3_c1a_156 k0_c1a_156 k1_c1a_156 k2_c1a_156 k3_c1a_156 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_157 : Iv := ⟨(15/32), (1/2), (17557/25000), (76197/100000), (36629/50000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_c1a_157 : okI P12 I_c1a_157 = true := by decide +kernel
theorem w0_c1a_157 : (iP1 P12 I_c1a_157 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_157 : check .leaf (iP1 P12 I_c1a_157 T_c1a) = true := by decide +kernel
theorem w1_c1a_157 : (iP2 P12 I_c1a_157 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_157 : check .leaf (iP2 P12 I_c1a_157 T_c1a) = true := by decide +kernel
theorem w2_c1a_157 : (iP3 P12 I_c1a_157 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_157 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P12 I_c1a_157 T_c1a) = true := by decide +kernel
theorem w3_c1a_157 : (iP4 P12 I_c1a_157 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_157 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_c1a_157 T_c1a) = true := by decide +kernel
theorem bx_c1a_157 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_157.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_157.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_157 w0_c1a_157 w1_c1a_157 w2_c1a_157 w3_c1a_157 k0_c1a_157 k1_c1a_157 k2_c1a_157 k3_c1a_157 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_158 : Iv := ⟨(7/16), (29/64), (34649/50000), (36771/50000), (17861/25000), (82669/100000), (79159/100000), (80897/100000), (57/128)⟩
theorem ok_c1a_158 : okI P13 I_c1a_158 = true := by decide +kernel
theorem w0_c1a_158 : (iP1 P13 I_c1a_158 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_158 : check (.cut 2 .leaf .leaf) (iP1 P13 I_c1a_158 T_c1a) = true := by decide +kernel
theorem w1_c1a_158 : (iP2 P13 I_c1a_158 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_158 : check .leaf (iP2 P13 I_c1a_158 T_c1a) = true := by decide +kernel
theorem w2_c1a_158 : (iP3 P13 I_c1a_158 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_158 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_c1a_158 T_c1a) = true := by decide +kernel
theorem w3_c1a_158 : (iP4 P13 I_c1a_158 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_158 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_c1a_158 T_c1a) = true := by decide +kernel
theorem bx_c1a_158 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_158.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_158.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_158 w0_c1a_158 w1_c1a_158 w2_c1a_158 w3_c1a_158 k0_c1a_158 k1_c1a_158 k2_c1a_158 k3_c1a_158 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_159 : Iv := ⟨(29/64), (15/32), (17767/25000), (75321/100000), (73219/100000), (79159/100000), (75769/100000), (77449/100000), (59/128)⟩
theorem ok_c1a_159 : okI P13 I_c1a_159 = true := by decide +kernel
theorem w0_c1a_159 : (iP1 P13 I_c1a_159 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_159 : check .leaf (iP1 P13 I_c1a_159 T_c1a) = true := by decide +kernel
theorem w1_c1a_159 : (iP2 P13 I_c1a_159 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_159 : check .leaf (iP2 P13 I_c1a_159 T_c1a) = true := by decide +kernel
theorem w2_c1a_159 : (iP3 P13 I_c1a_159 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_159 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_c1a_159 T_c1a) = true := by decide +kernel
theorem w3_c1a_159 : (iP4 P13 I_c1a_159 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_159 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_c1a_159 T_c1a) = true := by decide +kernel
theorem bx_c1a_159 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_159.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_159.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_159 w0_c1a_159 w1_c1a_159 w2_c1a_159 w3_c1a_159 k0_c1a_159 k1_c1a_159 k2_c1a_159 k3_c1a_159 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_160 : Iv := ⟨(7/16), (29/64), (7173/10000), (18989/25000), (73867/100000), (82669/100000), (79159/100000), (80897/100000), (57/128)⟩
theorem ok_c1a_160 : okI P14 I_c1a_160 = true := by decide +kernel
theorem w0_c1a_160 : (iP1 P14 I_c1a_160 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_160 : check (.cut 2 .leaf .leaf) (iP1 P14 I_c1a_160 T_c1a) = true := by decide +kernel
theorem w1_c1a_160 : (iP2 P14 I_c1a_160 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_160 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_160 T_c1a) = true := by decide +kernel
theorem w2_c1a_160 : (iP3 P14 I_c1a_160 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_160 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P14 I_c1a_160 T_c1a) = true := by decide +kernel
theorem w3_c1a_160 : (iP4 P14 I_c1a_160 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_160 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P14 I_c1a_160 T_c1a) = true := by decide +kernel
theorem bx_c1a_160 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_160.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_160.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_160 w0_c1a_160 w1_c1a_160 w2_c1a_160 w3_c1a_160 k0_c1a_160 k1_c1a_160 k2_c1a_160 k3_c1a_160 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_161 : Iv := ⟨(29/64), (15/32), (36771/50000), (38887/50000), (37841/50000), (79159/100000), (75769/100000), (77449/100000), (59/128)⟩
theorem ok_c1a_161 : okI P14 I_c1a_161 = true := by decide +kernel
theorem w0_c1a_161 : (iP1 P14 I_c1a_161 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_161 : check (.cut 2 .leaf .leaf) (iP1 P14 I_c1a_161 T_c1a) = true := by decide +kernel
theorem w1_c1a_161 : (iP2 P14 I_c1a_161 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_161 : check .leaf (iP2 P14 I_c1a_161 T_c1a) = true := by decide +kernel
theorem w2_c1a_161 : (iP3 P14 I_c1a_161 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_161 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P14 I_c1a_161 T_c1a) = true := by decide +kernel
theorem w3_c1a_161 : (iP4 P14 I_c1a_161 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_161 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P14 I_c1a_161 T_c1a) = true := by decide +kernel
theorem bx_c1a_161 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_161.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_161.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_161 w0_c1a_161 w1_c1a_161 w2_c1a_161 w3_c1a_161 k0_c1a_161 k1_c1a_161 k2_c1a_161 k3_c1a_161 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_162 : Iv := ⟨(15/32), (1/2), (72807/100000), (19697/25000), (18961/25000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_c1a_162 : okI P13 I_c1a_162 = true := by decide +kernel
theorem w0_c1a_162 : (iP1 P13 I_c1a_162 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_162 : check .leaf (iP1 P13 I_c1a_162 T_c1a) = true := by decide +kernel
theorem w1_c1a_162 : (iP2 P13 I_c1a_162 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_162 : check .leaf (iP2 P13 I_c1a_162 T_c1a) = true := by decide +kernel
theorem w2_c1a_162 : (iP3 P13 I_c1a_162 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_162 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P13 I_c1a_162 T_c1a) = true := by decide +kernel
theorem w3_c1a_162 : (iP4 P13 I_c1a_162 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_162 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_c1a_162 T_c1a) = true := by decide +kernel
theorem bx_c1a_162 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_162.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_162.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_162 w0_c1a_162 w1_c1a_162 w2_c1a_162 w3_c1a_162 k0_c1a_162 k1_c1a_162 k2_c1a_162 k3_c1a_162 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_163 : Iv := ⟨(15/32), (1/2), (75321/100000), (40657/50000), (19591/25000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_c1a_163 : okI P14 I_c1a_163 = true := by decide +kernel
theorem w0_c1a_163 : (iP1 P14 I_c1a_163 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_163 : check .leaf (iP1 P14 I_c1a_163 T_c1a) = true := by decide +kernel
theorem w1_c1a_163 : (iP2 P14 I_c1a_163 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_163 : check .leaf (iP2 P14 I_c1a_163 T_c1a) = true := by decide +kernel
theorem w2_c1a_163 : (iP3 P14 I_c1a_163 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_163 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P14 I_c1a_163 T_c1a) = true := by decide +kernel
theorem w3_c1a_163 : (iP4 P14 I_c1a_163 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_163 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P14 I_c1a_163 T_c1a) = true := by decide +kernel
theorem bx_c1a_163 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_163.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_163.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_163 w0_c1a_163 w1_c1a_163 w2_c1a_163 w3_c1a_163 k0_c1a_163 k1_c1a_163 k2_c1a_163 k3_c1a_163 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_164 : Iv := ⟨(1/2), (17/32), (11811/20000), (2599/4000), (3103/5000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_c1a_164 : okI P9 I_c1a_164 = true := by decide +kernel
theorem w0_c1a_164 : (iP1 P9 I_c1a_164 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_164 : check .leaf (iP1 P9 I_c1a_164 T_c1a) = true := by decide +kernel
theorem w1_c1a_164 : (iP2 P9 I_c1a_164 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_164 : check .leaf (iP2 P9 I_c1a_164 T_c1a) = true := by decide +kernel
theorem w2_c1a_164 : (iP3 P9 I_c1a_164 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_164 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P9 I_c1a_164 T_c1a) = true := by decide +kernel
theorem w3_c1a_164 : (iP4 P9 I_c1a_164 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_164 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P9 I_c1a_164 T_c1a) = true := by decide +kernel
theorem bx_c1a_164 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_164.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_164.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_164 w0_c1a_164 w1_c1a_164 w2_c1a_164 w3_c1a_164 k0_c1a_164 k1_c1a_164 k2_c1a_164 k3_c1a_164 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_165 : Iv := ⟨(17/32), (9/16), (12361/20000), (67747/100000), (64821/100000), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_c1a_165 : okI P9 I_c1a_165 = true := by decide +kernel
theorem w0_c1a_165 : (iP1 P9 I_c1a_165 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_165 : check .leaf (iP1 P9 I_c1a_165 T_c1a) = true := by decide +kernel
theorem w1_c1a_165 : (iP2 P9 I_c1a_165 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_165 : check .leaf (iP2 P9 I_c1a_165 T_c1a) = true := by decide +kernel
theorem w2_c1a_165 : (iP3 P9 I_c1a_165 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_165 : check (.cut 2 .leaf .leaf) (iP3 P9 I_c1a_165 T_c1a) = true := by decide +kernel
theorem w3_c1a_165 : (iP4 P9 I_c1a_165 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_165 : check (.cut 2 .leaf .leaf) (iP4 P9 I_c1a_165 T_c1a) = true := by decide +kernel
theorem bx_c1a_165 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_165.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_165.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_165 w0_c1a_165 w1_c1a_165 w2_c1a_165 w3_c1a_165 k0_c1a_165 k1_c1a_165 k2_c1a_165 k3_c1a_165 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_166 : Iv := ⟨(1/2), (17/32), (15531/25000), (4253/6250), (65131/100000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_c1a_166 : okI P10 I_c1a_166 = true := by decide +kernel
theorem w0_c1a_166 : (iP1 P10 I_c1a_166 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_166 : check .leaf (iP1 P10 I_c1a_166 T_c1a) = true := by decide +kernel
theorem w1_c1a_166 : (iP2 P10 I_c1a_166 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_166 : check .leaf (iP2 P10 I_c1a_166 T_c1a) = true := by decide +kernel
theorem w2_c1a_166 : (iP3 P10 I_c1a_166 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_166 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P10 I_c1a_166 T_c1a) = true := by decide +kernel
theorem w3_c1a_166 : (iP4 P10 I_c1a_166 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_166 : check (.cut 2 .leaf .leaf) (iP4 P10 I_c1a_166 T_c1a) = true := by decide +kernel
theorem bx_c1a_166 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_166.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_166.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_166 w0_c1a_166 w1_c1a_166 w2_c1a_166 w3_c1a_166 k0_c1a_166 k1_c1a_166 k2_c1a_166 k3_c1a_166 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_167 : Iv := ⟨(17/32), (9/16), (2599/4000), (70911/100000), (16997/25000), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_c1a_167 : okI P10 I_c1a_167 = true := by decide +kernel
theorem w0_c1a_167 : (iP1 P10 I_c1a_167 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_167 : check .leaf (iP1 P10 I_c1a_167 T_c1a) = true := by decide +kernel
theorem w1_c1a_167 : (iP2 P10 I_c1a_167 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_167 : check .leaf (iP2 P10 I_c1a_167 T_c1a) = true := by decide +kernel
theorem w2_c1a_167 : (iP3 P10 I_c1a_167 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_167 : check (.cut 2 .leaf .leaf) (iP3 P10 I_c1a_167 T_c1a) = true := by decide +kernel
theorem w3_c1a_167 : (iP4 P10 I_c1a_167 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_167 : check (.cut 2 .leaf .leaf) (iP4 P10 I_c1a_167 T_c1a) = true := by decide +kernel
theorem bx_c1a_167 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_167.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_167.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_167 w0_c1a_167 w1_c1a_167 w2_c1a_167 w3_c1a_167 k0_c1a_167 k1_c1a_167 k2_c1a_167 k3_c1a_167 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_168 : Iv := ⟨(9/16), (5/8), (403/625), (76401/100000), (70619/100000), (57537/100000), (47001/100000), (52129/100000), (19/32)⟩
theorem ok_c1a_168 : okI P5 I_c1a_168 = true := by decide +kernel
theorem w0_c1a_168 : (iP1 P5 I_c1a_168 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_168 : check .leaf (iP1 P5 I_c1a_168 T_c1a) = true := by decide +kernel
theorem w1_c1a_168 : (iP2 P5 I_c1a_168 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_168 : check .leaf (iP2 P5 I_c1a_168 T_c1a) = true := by decide +kernel
theorem w2_c1a_168 : (iP3 P5 I_c1a_168 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_168 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P5 I_c1a_168 T_c1a) = true := by decide +kernel
theorem w3_c1a_168 : (iP4 P5 I_c1a_168 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_168 : check (.cut 2 .leaf .leaf) (iP4 P5 I_c1a_168 T_c1a) = true := by decide +kernel
theorem bx_c1a_168 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_168.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_168.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_168 w0_c1a_168 w1_c1a_168 w2_c1a_168 w3_c1a_168 k0_c1a_168 k1_c1a_168 k2_c1a_168 k3_c1a_168 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_169 : Iv := ⟨(1/2), (17/32), (32551/50000), (7103/10000), (68111/100000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_c1a_169 : okI P7 I_c1a_169 = true := by decide +kernel
theorem w0_c1a_169 : (iP1 P7 I_c1a_169 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_169 : check .leaf (iP1 P7 I_c1a_169 T_c1a) = true := by decide +kernel
theorem w1_c1a_169 : (iP2 P7 I_c1a_169 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_169 : check .leaf (iP2 P7 I_c1a_169 T_c1a) = true := by decide +kernel
theorem w2_c1a_169 : (iP3 P7 I_c1a_169 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_169 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P7 I_c1a_169 T_c1a) = true := by decide +kernel
theorem w3_c1a_169 : (iP4 P7 I_c1a_169 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_169 : check (.cut 2 .leaf .leaf) (iP4 P7 I_c1a_169 T_c1a) = true := by decide +kernel
theorem bx_c1a_169 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_169.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_169.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_169 w0_c1a_169 w1_c1a_169 w2_c1a_169 w3_c1a_169 k0_c1a_169 k1_c1a_169 k2_c1a_169 k3_c1a_169 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_170 : Iv := ⟨(1/2), (17/32), (67993/100000), (2957/4000), (17751/25000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_c1a_170 : okI P8 I_c1a_170 = true := by decide +kernel
theorem w0_c1a_170 : (iP1 P8 I_c1a_170 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_170 : check .leaf (iP1 P8 I_c1a_170 T_c1a) = true := by decide +kernel
theorem w1_c1a_170 : (iP2 P8 I_c1a_170 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_170 : check .leaf (iP2 P8 I_c1a_170 T_c1a) = true := by decide +kernel
theorem w2_c1a_170 : (iP3 P8 I_c1a_170 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_170 : check (.cut 2 (.cut 0 .leaf .leaf) .leaf) (iP3 P8 I_c1a_170 T_c1a) = true := by decide +kernel
theorem w3_c1a_170 : (iP4 P8 I_c1a_170 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_170 : check (.cut 2 .leaf .leaf) (iP4 P8 I_c1a_170 T_c1a) = true := by decide +kernel
theorem bx_c1a_170 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_170.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_170.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_170 w0_c1a_170 w1_c1a_170 w2_c1a_170 w3_c1a_170 k0_c1a_170 k1_c1a_170 k2_c1a_170 k3_c1a_170 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_171 : Iv := ⟨(17/32), (9/16), (4253/6250), (9619/12500), (72601/100000), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_c1a_171 : okI P6 I_c1a_171 = true := by decide +kernel
theorem w0_c1a_171 : (iP1 P6 I_c1a_171 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_171 : check .leaf (iP1 P6 I_c1a_171 T_c1a) = true := by decide +kernel
theorem w1_c1a_171 : (iP2 P6 I_c1a_171 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_171 : check .leaf (iP2 P6 I_c1a_171 T_c1a) = true := by decide +kernel
theorem w2_c1a_171 : (iP3 P6 I_c1a_171 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_171 : check (.cut 2 .leaf .leaf) (iP3 P6 I_c1a_171 T_c1a) = true := by decide +kernel
theorem w3_c1a_171 : (iP4 P6 I_c1a_171 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_171 : check (.cut 2 .leaf .leaf) (iP4 P6 I_c1a_171 T_c1a) = true := by decide +kernel
theorem bx_c1a_171 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_171.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_171.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_171 w0_c1a_171 w1_c1a_171 w2_c1a_171 w3_c1a_171 k0_c1a_171 k1_c1a_171 k2_c1a_171 k3_c1a_171 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_172 : Iv := ⟨(9/16), (5/8), (70911/100000), (16549/20000), (19251/25000), (57537/100000), (47001/100000), (52129/100000), (19/32)⟩
theorem ok_c1a_172 : okI P6 I_c1a_172 = true := by decide +kernel
theorem w0_c1a_172 : (iP1 P6 I_c1a_172 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_172 : check .leaf (iP1 P6 I_c1a_172 T_c1a) = true := by decide +kernel
theorem w1_c1a_172 : (iP2 P6 I_c1a_172 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_172 : check .leaf (iP2 P6 I_c1a_172 T_c1a) = true := by decide +kernel
theorem w2_c1a_172 : (iP3 P6 I_c1a_172 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_172 : check (.cut 2 .leaf .leaf) (iP3 P6 I_c1a_172 T_c1a) = true := by decide +kernel
theorem w3_c1a_172 : (iP4 P6 I_c1a_172 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_172 : check (.cut 2 .leaf .leaf) (iP4 P6 I_c1a_172 T_c1a) = true := by decide +kernel
theorem bx_c1a_172 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_172.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_172.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_172 w0_c1a_172 w1_c1a_172 w2_c1a_172 w3_c1a_172 k0_c1a_172 k1_c1a_172 k2_c1a_172 k3_c1a_172 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_173 : Iv := ⟨(1/2), (17/32), (70803/100000), (3179/4000), (37617/50000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_c1a_173 : okI P3 I_c1a_173 = true := by decide +kernel
theorem w0_c1a_173 : (iP1 P3 I_c1a_173 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_173 : check .leaf (iP1 P3 I_c1a_173 T_c1a) = true := by decide +kernel
theorem w1_c1a_173 : (iP2 P3 I_c1a_173 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_173 : check .leaf (iP2 P3 I_c1a_173 T_c1a) = true := by decide +kernel
theorem w2_c1a_173 : (iP3 P3 I_c1a_173 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_173 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_c1a_173 T_c1a) = true := by decide +kernel
theorem w3_c1a_173 : (iP4 P3 I_c1a_173 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_173 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_c1a_173 T_c1a) = true := by decide +kernel
theorem bx_c1a_173 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_173.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_173.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_173 w0_c1a_173 w1_c1a_173 w2_c1a_173 w3_c1a_173 k0_c1a_173 k1_c1a_173 k2_c1a_173 k3_c1a_173 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_174 : Iv := ⟨(17/32), (9/16), (2957/4000), (1653/2000), (4899/6250), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_c1a_174 : okI P3 I_c1a_174 = true := by decide +kernel
theorem w0_c1a_174 : (iP1 P3 I_c1a_174 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_174 : check .leaf (iP1 P3 I_c1a_174 T_c1a) = true := by decide +kernel
theorem w1_c1a_174 : (iP2 P3 I_c1a_174 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_174 : check .leaf (iP2 P3 I_c1a_174 T_c1a) = true := by decide +kernel
theorem w2_c1a_174 : (iP3 P3 I_c1a_174 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_174 : check (.cut 2 .leaf .leaf) (iP3 P3 I_c1a_174 T_c1a) = true := by decide +kernel
theorem w3_c1a_174 : (iP4 P3 I_c1a_174 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_174 : check (.cut 2 .leaf .leaf) (iP4 P3 I_c1a_174 T_c1a) = true := by decide +kernel
theorem bx_c1a_174 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_174.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_174.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_174 w0_c1a_174 w1_c1a_174 w2_c1a_174 w3_c1a_174 k0_c1a_174 k1_c1a_174 k2_c1a_174 k3_c1a_174 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_175 : Iv := ⟨(1/2), (17/32), (76197/100000), (42367/50000), (40279/50000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_c1a_175 : okI P4 I_c1a_175 = true := by decide +kernel
theorem w0_c1a_175 : (iP1 P4 I_c1a_175 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_175 : check .leaf (iP1 P4 I_c1a_175 T_c1a) = true := by decide +kernel
theorem w1_c1a_175 : (iP2 P4 I_c1a_175 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_175 : check .leaf (iP2 P4 I_c1a_175 T_c1a) = true := by decide +kernel
theorem w2_c1a_175 : (iP3 P4 I_c1a_175 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_175 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P4 I_c1a_175 T_c1a) = true := by decide +kernel
theorem w3_c1a_175 : (iP4 P4 I_c1a_175 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_175 : check (.cut 2 .leaf .leaf) (iP4 P4 I_c1a_175 T_c1a) = true := by decide +kernel
theorem bx_c1a_175 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_175.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_175.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_175 w0_c1a_175 w1_c1a_175 w2_c1a_175 w3_c1a_175 k0_c1a_175 k1_c1a_175 k2_c1a_175 k3_c1a_175 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_176 : Iv := ⟨(17/32), (9/16), (3179/4000), (2201/2500), (83851/100000), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_c1a_176 : okI P4 I_c1a_176 = true := by decide +kernel
theorem w0_c1a_176 : (iP1 P4 I_c1a_176 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_176 : check .leaf (iP1 P4 I_c1a_176 T_c1a) = true := by decide +kernel
theorem w1_c1a_176 : (iP2 P4 I_c1a_176 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_176 : check .leaf (iP2 P4 I_c1a_176 T_c1a) = true := by decide +kernel
theorem w2_c1a_176 : (iP3 P4 I_c1a_176 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_176 : check (.cut 2 .leaf .leaf) (iP3 P4 I_c1a_176 T_c1a) = true := by decide +kernel
theorem w3_c1a_176 : (iP4 P4 I_c1a_176 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_176 : check (.cut 2 .leaf .leaf) (iP4 P4 I_c1a_176 T_c1a) = true := by decide +kernel
theorem bx_c1a_176 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_176.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_176.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_176 w0_c1a_176 w1_c1a_176 w2_c1a_176 w3_c1a_176 k0_c1a_176 k1_c1a_176 k2_c1a_176 k3_c1a_176 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_177 : Iv := ⟨(9/16), (5/8), (9619/12500), (94341/100000), (43013/50000), (57537/100000), (47001/100000), (52129/100000), (19/32)⟩
theorem ok_c1a_177 : okI P2 I_c1a_177 = true := by decide +kernel
theorem w0_c1a_177 : (iP1 P2 I_c1a_177 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_177 : check .leaf (iP1 P2 I_c1a_177 T_c1a) = true := by decide +kernel
theorem w1_c1a_177 : (iP2 P2 I_c1a_177 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_177 : check .leaf (iP2 P2 I_c1a_177 T_c1a) = true := by decide +kernel
theorem w2_c1a_177 : (iP3 P2 I_c1a_177 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_177 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_c1a_177 T_c1a) = true := by decide +kernel
theorem w3_c1a_177 : (iP4 P2 I_c1a_177 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_177 : check (.cut 2 .leaf .leaf) (iP4 P2 I_c1a_177 T_c1a) = true := by decide +kernel
theorem bx_c1a_177 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_177.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_177.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_177 w0_c1a_177 w1_c1a_177 w2_c1a_177 w3_c1a_177 k0_c1a_177 k1_c1a_177 k2_c1a_177 k3_c1a_177 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_178 : Iv := ⟨(5/8), (11/16), (34813/50000), (16321/20000), (18949/25000), (47001/100000), (3747/10000), (42121/100000), (21/32)⟩
theorem ok_c1a_178 : okI P5 I_c1a_178 = true := by decide +kernel
theorem w0_c1a_178 : (iP1 P5 I_c1a_178 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_178 : check .leaf (iP1 P5 I_c1a_178 T_c1a) = true := by decide +kernel
theorem w1_c1a_178 : (iP2 P5 I_c1a_178 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_178 : check .leaf (iP2 P5 I_c1a_178 T_c1a) = true := by decide +kernel
theorem w2_c1a_178 : (iP3 P5 I_c1a_178 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_178 : check .leaf (iP3 P5 I_c1a_178 T_c1a) = true := by decide +kernel
theorem w3_c1a_178 : (iP4 P5 I_c1a_178 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_178 : check .leaf (iP4 P5 I_c1a_178 T_c1a) = true := by decide +kernel
theorem bx_c1a_178 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_178.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_178.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_178 w0_c1a_178 w1_c1a_178 w2_c1a_178 w3_c1a_178 k0_c1a_178 k1_c1a_178 k2_c1a_178 k3_c1a_178 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window

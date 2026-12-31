import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 006

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c1a_116 : Iv := ⟨(27/64), (7/16), (57331/100000), (15407/25000), (3719/6250), (17261/20000), (82669/100000), (84469/100000), (55/128)⟩
theorem ok_c1a_116 : okI P7 I_c1a_116 = true := by decide +kernel
theorem w0_c1a_116 : (iP1 P7 I_c1a_116 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_116 : check .leaf (iP1 P7 I_c1a_116 T_c1a) = true := by decide +kernel
theorem w1_c1a_116 : (iP2 P7 I_c1a_116 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_116 : check .leaf (iP2 P7 I_c1a_116 T_c1a) = true := by decide +kernel
theorem w2_c1a_116 : (iP3 P7 I_c1a_116 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_116 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P7 I_c1a_116 T_c1a) = true := by decide +kernel
theorem w3_c1a_116 : (iP4 P7 I_c1a_116 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_116 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_c1a_116 T_c1a) = true := by decide +kernel
theorem bx_c1a_116 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_116.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_116.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_116 w0_c1a_116 w1_c1a_116 w2_c1a_116 w3_c1a_116 k0_c1a_116 k1_c1a_116 k2_c1a_116 k3_c1a_116 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_117 : Iv := ⟨(13/32), (27/64), (29143/50000), (62543/100000), (60439/100000), (90079/100000), (17261/20000), (88173/100000), (53/128)⟩
theorem ok_c1a_117 : okI P8 I_c1a_117 = true := by decide +kernel
theorem w0_c1a_117 : (iP1 P8 I_c1a_117 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_117 : check .leaf (iP1 P8 I_c1a_117 T_c1a) = true := by decide +kernel
theorem w1_c1a_117 : (iP2 P8 I_c1a_117 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_117 : check .leaf (iP2 P8 I_c1a_117 T_c1a) = true := by decide +kernel
theorem w2_c1a_117 : (iP3 P8 I_c1a_117 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_117 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P8 I_c1a_117 T_c1a) = true := by decide +kernel
theorem w3_c1a_117 : (iP4 P8 I_c1a_117 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_117 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_c1a_117 T_c1a) = true := by decide +kernel
theorem bx_c1a_117 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_117.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_117.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_117 w0_c1a_117 w1_c1a_117 w2_c1a_117 w3_c1a_117 k0_c1a_117 k1_c1a_117 k2_c1a_117 k3_c1a_117 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_118 : Iv := ⟨(27/64), (7/16), (59971/100000), (257/400), (12427/20000), (17261/20000), (82669/100000), (84469/100000), (55/128)⟩
theorem ok_c1a_118 : okI P8 I_c1a_118 = true := by decide +kernel
theorem w0_c1a_118 : (iP1 P8 I_c1a_118 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_118 : check .leaf (iP1 P8 I_c1a_118 T_c1a) = true := by decide +kernel
theorem w1_c1a_118 : (iP2 P8 I_c1a_118 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_118 : check .leaf (iP2 P8 I_c1a_118 T_c1a) = true := by decide +kernel
theorem w2_c1a_118 : (iP3 P8 I_c1a_118 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_118 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P8 I_c1a_118 T_c1a) = true := by decide +kernel
theorem w3_c1a_118 : (iP4 P8 I_c1a_118 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_118 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_c1a_118 T_c1a) = true := by decide +kernel
theorem bx_c1a_118 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_118.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_118.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_118 w0_c1a_118 w1_c1a_118 w2_c1a_118 w3_c1a_118 k0_c1a_118 k1_c1a_118 k2_c1a_118 k3_c1a_118 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_119 : Iv := ⟨(7/16), (29/64), (53319/100000), (57689/100000), (55529/100000), (82669/100000), (79159/100000), (80897/100000), (57/128)⟩
theorem ok_c1a_119 : okI P9 I_c1a_119 = true := by decide +kernel
theorem w0_c1a_119 : (iP1 P9 I_c1a_119 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_119 : check .leaf (iP1 P9 I_c1a_119 T_c1a) = true := by decide +kernel
theorem w1_c1a_119 : (iP2 P9 I_c1a_119 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_119 : check .leaf (iP2 P9 I_c1a_119 T_c1a) = true := by decide +kernel
theorem w2_c1a_119 : (iP3 P9 I_c1a_119 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_119 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P9 I_c1a_119 T_c1a) = true := by decide +kernel
theorem w3_c1a_119 : (iP4 P9 I_c1a_119 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_119 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP4 P9 I_c1a_119 T_c1a) = true := by decide +kernel
theorem bx_c1a_119 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_119.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_119.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_119 w0_c1a_119 w1_c1a_119 w2_c1a_119 w3_c1a_119 k0_c1a_119 k1_c1a_119 k2_c1a_119 k3_c1a_119 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_120 : Iv := ⟨(29/64), (15/32), (1712/3125), (59189/100000), (57013/100000), (79159/100000), (75769/100000), (77449/100000), (59/128)⟩
theorem ok_c1a_120 : okI P9 I_c1a_120 = true := by decide +kernel
theorem w0_c1a_120 : (iP1 P9 I_c1a_120 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_120 : check .leaf (iP1 P9 I_c1a_120 T_c1a) = true := by decide +kernel
theorem w1_c1a_120 : (iP2 P9 I_c1a_120 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_120 : check .leaf (iP2 P9 I_c1a_120 T_c1a) = true := by decide +kernel
theorem w2_c1a_120 : (iP3 P9 I_c1a_120 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_120 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P9 I_c1a_120 T_c1a) = true := by decide +kernel
theorem w3_c1a_120 : (iP4 P9 I_c1a_120 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_120 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P9 I_c1a_120 T_c1a) = true := by decide +kernel
theorem bx_c1a_120 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_120.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_120.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_120 w0_c1a_120 w1_c1a_120 w2_c1a_120 w3_c1a_120 k0_c1a_120 k1_c1a_120 k2_c1a_120 k3_c1a_120 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_121 : Iv := ⟨(7/16), (29/64), (28083/50000), (1891/3125), (14591/25000), (82669/100000), (79159/100000), (80897/100000), (57/128)⟩
theorem ok_c1a_121 : okI P10 I_c1a_121 = true := by decide +kernel
theorem w0_c1a_121 : (iP1 P10 I_c1a_121 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_121 : check .leaf (iP1 P10 I_c1a_121 T_c1a) = true := by decide +kernel
theorem w1_c1a_121 : (iP2 P10 I_c1a_121 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_121 : check .leaf (iP2 P10 I_c1a_121 T_c1a) = true := by decide +kernel
theorem w2_c1a_121 : (iP3 P10 I_c1a_121 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_121 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P10 I_c1a_121 T_c1a) = true := by decide +kernel
theorem w3_c1a_121 : (iP4 P10 I_c1a_121 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_121 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P10 I_c1a_121 T_c1a) = true := by decide +kernel
theorem bx_c1a_121 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_121.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_121.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_121 w0_c1a_121 w1_c1a_121 w2_c1a_121 w3_c1a_121 k0_c1a_121 k1_c1a_121 k2_c1a_121 k3_c1a_121 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_122 : Iv := ⟨(29/64), (15/32), (57689/100000), (12413/20000), (59903/100000), (79159/100000), (75769/100000), (77449/100000), (59/128)⟩
theorem ok_c1a_122 : okI P10 I_c1a_122 = true := by decide +kernel
theorem w0_c1a_122 : (iP1 P10 I_c1a_122 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_122 : check .leaf (iP1 P10 I_c1a_122 T_c1a) = true := by decide +kernel
theorem w1_c1a_122 : (iP2 P10 I_c1a_122 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_122 : check .leaf (iP2 P10 I_c1a_122 T_c1a) = true := by decide +kernel
theorem w2_c1a_122 : (iP3 P10 I_c1a_122 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_122 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P10 I_c1a_122 T_c1a) = true := by decide +kernel
theorem w3_c1a_122 : (iP4 P10 I_c1a_122 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_122 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P10 I_c1a_122 T_c1a) = true := by decide +kernel
theorem bx_c1a_122 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_122.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_122.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_122 w0_c1a_122 w1_c1a_122 w2_c1a_122 w3_c1a_122 k0_c1a_122 k1_c1a_122 k2_c1a_122 k3_c1a_122 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_123 : Iv := ⟨(15/32), (31/64), (14057/25000), (15167/25000), (29237/50000), (75769/100000), (7249/10000), (14823/20000), (61/128)⟩
theorem ok_c1a_123 : okI P9 I_c1a_123 = true := by decide +kernel
theorem w0_c1a_123 : (iP1 P9 I_c1a_123 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_123 : check .leaf (iP1 P9 I_c1a_123 T_c1a) = true := by decide +kernel
theorem w1_c1a_123 : (iP2 P9 I_c1a_123 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_123 : check .leaf (iP2 P9 I_c1a_123 T_c1a) = true := by decide +kernel
theorem w2_c1a_123 : (iP3 P9 I_c1a_123 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_123 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P9 I_c1a_123 T_c1a) = true := by decide +kernel
theorem w3_c1a_123 : (iP4 P9 I_c1a_123 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_123 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P9 I_c1a_123 T_c1a) = true := by decide +kernel
theorem bx_c1a_123 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_123.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_123.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_123 w0_c1a_123 w1_c1a_123 w2_c1a_123 w3_c1a_123 k0_c1a_123 k1_c1a_123 k2_c1a_123 k3_c1a_123 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_124 : Iv := ⟨(31/64), (1/2), (14413/25000), (15531/25000), (29957/50000), (7249/10000), (13863/20000), (70889/100000), (63/128)⟩
theorem ok_c1a_124 : okI P9 I_c1a_124 = true := by decide +kernel
theorem w0_c1a_124 : (iP1 P9 I_c1a_124 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_124 : check .leaf (iP1 P9 I_c1a_124 T_c1a) = true := by decide +kernel
theorem w1_c1a_124 : (iP2 P9 I_c1a_124 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_124 : check .leaf (iP2 P9 I_c1a_124 T_c1a) = true := by decide +kernel
theorem w2_c1a_124 : (iP3 P9 I_c1a_124 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_124 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P9 I_c1a_124 T_c1a) = true := by decide +kernel
theorem w3_c1a_124 : (iP4 P9 I_c1a_124 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_124 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P9 I_c1a_124 T_c1a) = true := by decide +kernel
theorem bx_c1a_124 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_124.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_124.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_124 w0_c1a_124 w1_c1a_124 w2_c1a_124 w3_c1a_124 k0_c1a_124 k1_c1a_124 k2_c1a_124 k3_c1a_124 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_125 : Iv := ⟨(15/32), (31/64), (59189/100000), (12719/20000), (30709/50000), (75769/100000), (7249/10000), (14823/20000), (61/128)⟩
theorem ok_c1a_125 : okI P10 I_c1a_125 = true := by decide +kernel
theorem w0_c1a_125 : (iP1 P10 I_c1a_125 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_125 : check .leaf (iP1 P10 I_c1a_125 T_c1a) = true := by decide +kernel
theorem w1_c1a_125 : (iP2 P10 I_c1a_125 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_125 : check .leaf (iP2 P10 I_c1a_125 T_c1a) = true := by decide +kernel
theorem w2_c1a_125 : (iP3 P10 I_c1a_125 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_125 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P10 I_c1a_125 T_c1a) = true := by decide +kernel
theorem w3_c1a_125 : (iP4 P10 I_c1a_125 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_125 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P10 I_c1a_125 T_c1a) = true := by decide +kernel
theorem bx_c1a_125 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_125.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_125.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_125 w0_c1a_125 w1_c1a_125 w2_c1a_125 w3_c1a_125 k0_c1a_125 k1_c1a_125 k2_c1a_125 k3_c1a_125 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_126 : Iv := ⟨(31/64), (1/2), (15167/25000), (32551/50000), (62911/100000), (7249/10000), (13863/20000), (70889/100000), (63/128)⟩
theorem ok_c1a_126 : okI P10 I_c1a_126 = true := by decide +kernel
theorem w0_c1a_126 : (iP1 P10 I_c1a_126 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_126 : check .leaf (iP1 P10 I_c1a_126 T_c1a) = true := by decide +kernel
theorem w1_c1a_126 : (iP2 P10 I_c1a_126 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_126 : check .leaf (iP2 P10 I_c1a_126 T_c1a) = true := by decide +kernel
theorem w2_c1a_126 : (iP3 P10 I_c1a_126 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_126 : check (.cut 2 .leaf .leaf) (iP3 P10 I_c1a_126 T_c1a) = true := by decide +kernel
theorem w3_c1a_126 : (iP4 P10 I_c1a_126 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_126 : check (.cut 2 .leaf .leaf) (iP4 P10 I_c1a_126 T_c1a) = true := by decide +kernel
theorem bx_c1a_126 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_126.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_126.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_126 w0_c1a_126 w1_c1a_126 w2_c1a_126 w3_c1a_126 k0_c1a_126 k1_c1a_126 k2_c1a_126 k3_c1a_126 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_127 : Iv := ⟨(7/16), (29/64), (29467/50000), (63257/100000), (382/625), (82669/100000), (79159/100000), (80897/100000), (57/128)⟩
theorem ok_c1a_127 : okI P7 I_c1a_127 = true := by decide +kernel
theorem w0_c1a_127 : (iP1 P7 I_c1a_127 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_127 : check .leaf (iP1 P7 I_c1a_127 T_c1a) = true := by decide +kernel
theorem w1_c1a_127 : (iP2 P7 I_c1a_127 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_127 : check .leaf (iP2 P7 I_c1a_127 T_c1a) = true := by decide +kernel
theorem w2_c1a_127 : (iP3 P7 I_c1a_127 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_127 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P7 I_c1a_127 T_c1a) = true := by decide +kernel
theorem w3_c1a_127 : (iP4 P7 I_c1a_127 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_127 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_c1a_127 T_c1a) = true := by decide +kernel
theorem bx_c1a_127 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_127.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_127.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_127 w0_c1a_127 w1_c1a_127 w2_c1a_127 w3_c1a_127 k0_c1a_127 k1_c1a_127 k2_c1a_127 k3_c1a_127 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_128 : Iv := ⟨(29/64), (15/32), (1891/3125), (64861/100000), (62711/100000), (79159/100000), (75769/100000), (77449/100000), (59/128)⟩
theorem ok_c1a_128 : okI P7 I_c1a_128 = true := by decide +kernel
theorem w0_c1a_128 : (iP1 P7 I_c1a_128 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_128 : check .leaf (iP1 P7 I_c1a_128 T_c1a) = true := by decide +kernel
theorem w1_c1a_128 : (iP2 P7 I_c1a_128 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_128 : check .leaf (iP2 P7 I_c1a_128 T_c1a) = true := by decide +kernel
theorem w2_c1a_128 : (iP3 P7 I_c1a_128 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_128 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P7 I_c1a_128 T_c1a) = true := by decide +kernel
theorem w3_c1a_128 : (iP4 P7 I_c1a_128 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_128 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_c1a_128 T_c1a) = true := by decide +kernel
theorem bx_c1a_128 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_128.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_128.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_128 w0_c1a_128 w1_c1a_128 w2_c1a_128 w3_c1a_128 k0_c1a_128 k1_c1a_128 k2_c1a_128 k3_c1a_128 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_129 : Iv := ⟨(7/16), (29/64), (15407/25000), (65929/100000), (63803/100000), (82669/100000), (79159/100000), (80897/100000), (57/128)⟩
theorem ok_c1a_129 : okI P8 I_c1a_129 = true := by decide +kernel
theorem w0_c1a_129 : (iP1 P8 I_c1a_129 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_129 : check .leaf (iP1 P8 I_c1a_129 T_c1a) = true := by decide +kernel
theorem w1_c1a_129 : (iP2 P8 I_c1a_129 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_129 : check .leaf (iP2 P8 I_c1a_129 T_c1a) = true := by decide +kernel
theorem w2_c1a_129 : (iP3 P8 I_c1a_129 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_129 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P8 I_c1a_129 T_c1a) = true := by decide +kernel
theorem w3_c1a_129 : (iP4 P8 I_c1a_129 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_129 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_c1a_129 T_c1a) = true := by decide +kernel
theorem bx_c1a_129 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_129.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_129.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_129 w0_c1a_129 w1_c1a_129 w2_c1a_129 w3_c1a_129 k0_c1a_129 k1_c1a_129 k2_c1a_129 k3_c1a_129 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_130 : Iv := ⟨(29/64), (15/32), (63257/100000), (3379/5000), (16361/25000), (79159/100000), (75769/100000), (77449/100000), (59/128)⟩
theorem ok_c1a_130 : okI P8 I_c1a_130 = true := by decide +kernel
theorem w0_c1a_130 : (iP1 P8 I_c1a_130 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_130 : check .leaf (iP1 P8 I_c1a_130 T_c1a) = true := by decide +kernel
theorem w1_c1a_130 : (iP2 P8 I_c1a_130 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_130 : check .leaf (iP2 P8 I_c1a_130 T_c1a) = true := by decide +kernel
theorem w2_c1a_130 : (iP3 P8 I_c1a_130 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_130 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P8 I_c1a_130 T_c1a) = true := by decide +kernel
theorem w3_c1a_130 : (iP4 P8 I_c1a_130 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_130 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_c1a_130 T_c1a) = true := by decide +kernel
theorem bx_c1a_130 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_130.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_130.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_130 w0_c1a_130 w1_c1a_130 w2_c1a_130 w3_c1a_130 k0_c1a_130 k1_c1a_130 k2_c1a_130 k3_c1a_130 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_131 : Iv := ⟨(15/32), (31/64), (12413/20000), (66439/100000), (32139/50000), (75769/100000), (7249/10000), (14823/20000), (61/128)⟩
theorem ok_c1a_131 : okI P7 I_c1a_131 = true := by decide +kernel
theorem w0_c1a_131 : (iP1 P7 I_c1a_131 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_131 : check .leaf (iP1 P7 I_c1a_131 T_c1a) = true := by decide +kernel
theorem w1_c1a_131 : (iP2 P7 I_c1a_131 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_131 : check .leaf (iP2 P7 I_c1a_131 T_c1a) = true := by decide +kernel
theorem w2_c1a_131 : (iP3 P7 I_c1a_131 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_131 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P7 I_c1a_131 T_c1a) = true := by decide +kernel
theorem w3_c1a_131 : (iP4 P7 I_c1a_131 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_131 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_c1a_131 T_c1a) = true := by decide +kernel
theorem bx_c1a_131 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_131.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_131.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_131 w0_c1a_131 w1_c1a_131 w2_c1a_131 w3_c1a_131 k0_c1a_131 k1_c1a_131 k2_c1a_131 k3_c1a_131 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_132 : Iv := ⟨(31/64), (1/2), (12719/20000), (67993/100000), (65819/100000), (7249/10000), (13863/20000), (70889/100000), (63/128)⟩
theorem ok_c1a_132 : okI P7 I_c1a_132 = true := by decide +kernel
theorem w0_c1a_132 : (iP1 P7 I_c1a_132 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_132 : check .leaf (iP1 P7 I_c1a_132 T_c1a) = true := by decide +kernel
theorem w1_c1a_132 : (iP2 P7 I_c1a_132 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_132 : check .leaf (iP2 P7 I_c1a_132 T_c1a) = true := by decide +kernel
theorem w2_c1a_132 : (iP3 P7 I_c1a_132 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_132 : check (.cut 2 .leaf .leaf) (iP3 P7 I_c1a_132 T_c1a) = true := by decide +kernel
theorem w3_c1a_132 : (iP4 P7 I_c1a_132 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_132 : check (.cut 2 .leaf .leaf) (iP4 P7 I_c1a_132 T_c1a) = true := by decide +kernel
theorem bx_c1a_132 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_132.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_132.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_132 w0_c1a_132 w1_c1a_132 w2_c1a_132 w3_c1a_132 k0_c1a_132 k1_c1a_132 k2_c1a_132 k3_c1a_132 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_133 : Iv := ⟨(15/32), (31/64), (64861/100000), (13841/20000), (33529/50000), (75769/100000), (7249/10000), (14823/20000), (61/128)⟩
theorem ok_c1a_133 : okI P8 I_c1a_133 = true := by decide +kernel
theorem w0_c1a_133 : (iP1 P8 I_c1a_133 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_133 : check .leaf (iP1 P8 I_c1a_133 T_c1a) = true := by decide +kernel
theorem w1_c1a_133 : (iP2 P8 I_c1a_133 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_133 : check .leaf (iP2 P8 I_c1a_133 T_c1a) = true := by decide +kernel
theorem w2_c1a_133 : (iP3 P8 I_c1a_133 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_133 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P8 I_c1a_133 T_c1a) = true := by decide +kernel
theorem w3_c1a_133 : (iP4 P8 I_c1a_133 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_133 : check (.cut 2 .leaf .leaf) (iP4 P8 I_c1a_133 T_c1a) = true := by decide +kernel
theorem bx_c1a_133 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_133.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_133.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_133 w0_c1a_133 w1_c1a_133 w2_c1a_133 w3_c1a_133 k0_c1a_133 k1_c1a_133 k2_c1a_133 k3_c1a_133 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_134 : Iv := ⟨(31/64), (1/2), (66439/100000), (70803/100000), (34323/50000), (7249/10000), (13863/20000), (70889/100000), (63/128)⟩
theorem ok_c1a_134 : okI P8 I_c1a_134 = true := by decide +kernel
theorem w0_c1a_134 : (iP1 P8 I_c1a_134 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_134 : check .leaf (iP1 P8 I_c1a_134 T_c1a) = true := by decide +kernel
theorem w1_c1a_134 : (iP2 P8 I_c1a_134 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_134 : check .leaf (iP2 P8 I_c1a_134 T_c1a) = true := by decide +kernel
theorem w2_c1a_134 : (iP3 P8 I_c1a_134 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_134 : check (.cut 2 .leaf .leaf) (iP3 P8 I_c1a_134 T_c1a) = true := by decide +kernel
theorem w3_c1a_134 : (iP4 P8 I_c1a_134 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_134 : check (.cut 2 .leaf .leaf) (iP4 P8 I_c1a_134 T_c1a) = true := by decide +kernel
theorem bx_c1a_134 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_134.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_134.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_134 w0_c1a_134 w1_c1a_134 w2_c1a_134 w3_c1a_134 k0_c1a_134 k1_c1a_134 k2_c1a_134 k3_c1a_134 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_135 : Iv := ⟨(3/8), (25/64), (28619/50000), (15361/25000), (11873/20000), (24521/25000), (94001/100000), (4801/5000), (49/128)⟩
theorem ok_c1a_135 : okI P11 I_c1a_135 = true := by decide +kernel
theorem w0_c1a_135 : (iP1 P11 I_c1a_135 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_135 : check (.cut 2 .leaf .leaf) (iP1 P11 I_c1a_135 T_c1a) = true := by decide +kernel
theorem w1_c1a_135 : (iP2 P11 I_c1a_135 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_135 : check .leaf (iP2 P11 I_c1a_135 T_c1a) = true := by decide +kernel
theorem w2_c1a_135 : (iP3 P11 I_c1a_135 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_135 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P11 I_c1a_135 T_c1a) = true := by decide +kernel
theorem w3_c1a_135 : (iP4 P11 I_c1a_135 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_135 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_c1a_135 T_c1a) = true := by decide +kernel
theorem bx_c1a_135 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_135.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_135.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_135 w0_c1a_135 w1_c1a_135 w2_c1a_135 w3_c1a_135 k0_c1a_135 k1_c1a_135 k2_c1a_135 k3_c1a_135 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_136 : Iv := ⟨(25/64), (13/32), (29519/50000), (1977/3125), (30587/50000), (94001/100000), (90079/100000), (4601/5000), (51/128)⟩
theorem ok_c1a_136 : okI P11 I_c1a_136 = true := by decide +kernel
theorem w0_c1a_136 : (iP1 P11 I_c1a_136 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_136 : check (.cut 2 .leaf .leaf) (iP1 P11 I_c1a_136 T_c1a) = true := by decide +kernel
theorem w1_c1a_136 : (iP2 P11 I_c1a_136 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_136 : check .leaf (iP2 P11 I_c1a_136 T_c1a) = true := by decide +kernel
theorem w2_c1a_136 : (iP3 P11 I_c1a_136 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_136 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P11 I_c1a_136 T_c1a) = true := by decide +kernel
theorem w3_c1a_136 : (iP4 P11 I_c1a_136 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_136 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_c1a_136 T_c1a) = true := by decide +kernel
theorem bx_c1a_136 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_136.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_136.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_136 w0_c1a_136 w1_c1a_136 w2_c1a_136 w3_c1a_136 k0_c1a_136 k1_c1a_136 k2_c1a_136 k3_c1a_136 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_137 : Iv := ⟨(3/8), (25/64), (59591/100000), (63793/100000), (12343/20000), (24521/25000), (94001/100000), (4801/5000), (49/128)⟩
theorem ok_c1a_137 : okI P12 I_c1a_137 = true := by decide +kernel
theorem w0_c1a_137 : (iP1 P12 I_c1a_137 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_137 : check (.cut 2 .leaf .leaf) (iP1 P12 I_c1a_137 T_c1a) = true := by decide +kernel
theorem w1_c1a_137 : (iP2 P12 I_c1a_137 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_137 : check .leaf (iP2 P12 I_c1a_137 T_c1a) = true := by decide +kernel
theorem w2_c1a_137 : (iP3 P12 I_c1a_137 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_137 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P12 I_c1a_137 T_c1a) = true := by decide +kernel
theorem w3_c1a_137 : (iP4 P12 I_c1a_137 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_137 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_c1a_137 T_c1a) = true := by decide +kernel
theorem bx_c1a_137 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_137.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_137.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_137 w0_c1a_137 w1_c1a_137 w2_c1a_137 w3_c1a_137 k0_c1a_137 k1_c1a_137 k2_c1a_137 k3_c1a_137 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_138 : Iv := ⟨(25/64), (13/32), (15361/25000), (32831/50000), (63577/100000), (94001/100000), (90079/100000), (4601/5000), (51/128)⟩
theorem ok_c1a_138 : okI P12 I_c1a_138 = true := by decide +kernel
theorem w0_c1a_138 : (iP1 P12 I_c1a_138 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_138 : check (.cut 2 .leaf .leaf) (iP1 P12 I_c1a_138 T_c1a) = true := by decide +kernel
theorem w1_c1a_138 : (iP2 P12 I_c1a_138 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_138 : check .leaf (iP2 P12 I_c1a_138 T_c1a) = true := by decide +kernel
theorem w2_c1a_138 : (iP3 P12 I_c1a_138 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_138 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P12 I_c1a_138 T_c1a) = true := by decide +kernel
theorem w3_c1a_138 : (iP4 P12 I_c1a_138 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_138 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_c1a_138 T_c1a) = true := by decide +kernel
theorem bx_c1a_138 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_138.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_138.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_138 w0_c1a_138 w1_c1a_138 w2_c1a_138 w3_c1a_138 k0_c1a_138 k1_c1a_138 k2_c1a_138 k3_c1a_138 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_139 : Iv := ⟨(13/32), (27/64), (30403/50000), (65051/100000), (7869/12500), (90079/100000), (17261/20000), (88173/100000), (53/128)⟩
theorem ok_c1a_139 : okI P11 I_c1a_139 = true := by decide +kernel
theorem w0_c1a_139 : (iP1 P11 I_c1a_139 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_139 : check .leaf (iP1 P11 I_c1a_139 T_c1a) = true := by decide +kernel
theorem w1_c1a_139 : (iP2 P11 I_c1a_139 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_139 : check .leaf (iP2 P11 I_c1a_139 T_c1a) = true := by decide +kernel
theorem w2_c1a_139 : (iP3 P11 I_c1a_139 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_139 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P11 I_c1a_139 T_c1a) = true := by decide +kernel
theorem w3_c1a_139 : (iP4 P11 I_c1a_139 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_139 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_c1a_139 T_c1a) = true := by decide +kernel
theorem bx_c1a_139 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_139.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_139.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_139 w0_c1a_139 w1_c1a_139 w2_c1a_139 w3_c1a_139 k0_c1a_139 k1_c1a_139 k2_c1a_139 k3_c1a_139 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_140 : Iv := ⟨(27/64), (7/16), (62543/100000), (33403/50000), (64699/100000), (17261/20000), (82669/100000), (84469/100000), (55/128)⟩
theorem ok_c1a_140 : okI P11 I_c1a_140 = true := by decide +kernel
theorem w0_c1a_140 : (iP1 P11 I_c1a_140 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_140 : check .leaf (iP1 P11 I_c1a_140 T_c1a) = true := by decide +kernel
theorem w1_c1a_140 : (iP2 P11 I_c1a_140 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_140 : check .leaf (iP2 P11 I_c1a_140 T_c1a) = true := by decide +kernel
theorem w2_c1a_140 : (iP3 P11 I_c1a_140 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_140 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P11 I_c1a_140 T_c1a) = true := by decide +kernel
theorem w3_c1a_140 : (iP4 P11 I_c1a_140 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_140 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_c1a_140 T_c1a) = true := by decide +kernel
theorem bx_c1a_140 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_140.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_140.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_140 w0_c1a_140 w1_c1a_140 w2_c1a_140 w3_c1a_140 k0_c1a_140 k1_c1a_140 k2_c1a_140 k3_c1a_140 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_141 : Iv := ⟨(13/32), (27/64), (1977/3125), (67497/100000), (16351/25000), (90079/100000), (17261/20000), (88173/100000), (53/128)⟩
theorem ok_c1a_141 : okI P12 I_c1a_141 = true := by decide +kernel
theorem w0_c1a_141 : (iP1 P12 I_c1a_141 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_141 : check (.cut 2 .leaf .leaf) (iP1 P12 I_c1a_141 T_c1a) = true := by decide +kernel
theorem w1_c1a_141 : (iP2 P12 I_c1a_141 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_141 : check .leaf (iP2 P12 I_c1a_141 T_c1a) = true := by decide +kernel
theorem w2_c1a_141 : (iP3 P12 I_c1a_141 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_141 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P12 I_c1a_141 T_c1a) = true := by decide +kernel
theorem w3_c1a_141 : (iP4 P12 I_c1a_141 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_141 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_c1a_141 T_c1a) = true := by decide +kernel
theorem bx_c1a_141 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_141.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_141.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_141 w0_c1a_141 w1_c1a_141 w2_c1a_141 w3_c1a_141 k0_c1a_141 k1_c1a_141 k2_c1a_141 k3_c1a_141 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_142 : Iv := ⟨(27/64), (7/16), (65051/100000), (34649/50000), (33599/50000), (17261/20000), (82669/100000), (84469/100000), (55/128)⟩
theorem ok_c1a_142 : okI P12 I_c1a_142 = true := by decide +kernel
theorem w0_c1a_142 : (iP1 P12 I_c1a_142 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_142 : check .leaf (iP1 P12 I_c1a_142 T_c1a) = true := by decide +kernel
theorem w1_c1a_142 : (iP2 P12 I_c1a_142 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_142 : check .leaf (iP2 P12 I_c1a_142 T_c1a) = true := by decide +kernel
theorem w2_c1a_142 : (iP3 P12 I_c1a_142 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_142 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P12 I_c1a_142 T_c1a) = true := by decide +kernel
theorem w3_c1a_142 : (iP4 P12 I_c1a_142 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_142 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_c1a_142 T_c1a) = true := by decide +kernel
theorem bx_c1a_142 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_142.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_142.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_142 w0_c1a_142 w1_c1a_142 w2_c1a_142 w3_c1a_142 k0_c1a_142 k1_c1a_142 k2_c1a_142 k3_c1a_142 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_143 : Iv := ⟨(3/8), (25/64), (61889/100000), (66089/100000), (16003/25000), (24521/25000), (94001/100000), (4801/5000), (49/128)⟩
theorem ok_c1a_143 : okI P13 I_c1a_143 = true := by decide +kernel
theorem w0_c1a_143 : (iP1 P13 I_c1a_143 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_143 : check (.cut 2 .leaf .leaf) (iP1 P13 I_c1a_143 T_c1a) = true := by decide +kernel
theorem w1_c1a_143 : (iP2 P13 I_c1a_143 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_143 : check (.cut 2 .leaf .leaf) (iP2 P13 I_c1a_143 T_c1a) = true := by decide +kernel
theorem w2_c1a_143 : (iP3 P13 I_c1a_143 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_143 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_c1a_143 T_c1a) = true := by decide +kernel
theorem w3_c1a_143 : (iP4 P13 I_c1a_143 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_143 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_c1a_143 T_c1a) = true := by decide +kernel
theorem bx_c1a_143 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_143.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_143.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_143 w0_c1a_143 w1_c1a_143 w2_c1a_143 w3_c1a_143 k0_c1a_143 k1_c1a_143 k2_c1a_143 k3_c1a_143 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_144 : Iv := ⟨(25/64), (13/32), (63793/100000), (13601/20000), (65923/100000), (94001/100000), (90079/100000), (4601/5000), (51/128)⟩
theorem ok_c1a_144 : okI P13 I_c1a_144 = true := by decide +kernel
theorem w0_c1a_144 : (iP1 P13 I_c1a_144 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_144 : check (.cut 2 .leaf .leaf) (iP1 P13 I_c1a_144 T_c1a) = true := by decide +kernel
theorem w1_c1a_144 : (iP2 P13 I_c1a_144 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_144 : check (.cut 2 .leaf .leaf) (iP2 P13 I_c1a_144 T_c1a) = true := by decide +kernel
theorem w2_c1a_144 : (iP3 P13 I_c1a_144 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_144 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_c1a_144 T_c1a) = true := by decide +kernel
theorem w3_c1a_144 : (iP4 P13 I_c1a_144 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_144 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_c1a_144 T_c1a) = true := by decide +kernel
theorem bx_c1a_144 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_144.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_144.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_144 w0_c1a_144 w1_c1a_144 w2_c1a_144 w3_c1a_144 k0_c1a_144 k1_c1a_144 k2_c1a_144 k3_c1a_144 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_145 : Iv := ⟨(3/8), (25/64), (12827/20000), (68333/100000), (66257/100000), (24521/25000), (94001/100000), (4801/5000), (49/128)⟩
theorem ok_c1a_145 : okI P14 I_c1a_145 = true := by decide +kernel
theorem w0_c1a_145 : (iP1 P14 I_c1a_145 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_145 : check (.cut 2 .leaf .leaf) (iP1 P14 I_c1a_145 T_c1a) = true := by decide +kernel
theorem w1_c1a_145 : (iP2 P14 I_c1a_145 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_145 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_145 T_c1a) = true := by decide +kernel
theorem w2_c1a_145 : (iP3 P14 I_c1a_145 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_145 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P14 I_c1a_145 T_c1a) = true := by decide +kernel
theorem w3_c1a_145 : (iP4 P14 I_c1a_145 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_145 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P14 I_c1a_145 T_c1a) = true := by decide +kernel
theorem bx_c1a_145 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_145.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_145.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_145 w0_c1a_145 w1_c1a_145 w2_c1a_145 w3_c1a_145 k0_c1a_145 k1_c1a_145 k2_c1a_145 k3_c1a_145 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window

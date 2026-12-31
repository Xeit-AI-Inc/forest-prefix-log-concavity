import FPL.Disp.Mixed.LowData

/-!
# 5.6(b) (computation) on [1.21, 1.61], part 005

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Low.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Low
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_r21_2 : Iv := ⟨(1/128), (1/64), (47/5000), (621/25000), (429/25000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_r21_2 : okI P0 I_r21_2 = true := by decide +kernel
theorem w0_r21_2 : (iP1 P0 I_r21_2 T_r21).wf = true := by decide +kernel
theorem k0_r21_2 : check .leaf (iP1 P0 I_r21_2 T_r21) = true := by decide +kernel
theorem w1_r21_2 : (iP2 P0 I_r21_2 T_r21).wf = true := by decide +kernel
theorem k1_r21_2 : check .leaf (iP2 P0 I_r21_2 T_r21) = true := by decide +kernel
theorem w2_r21_2 : (iP3 P0 I_r21_2 T_r21).wf = true := by decide +kernel
theorem k2_r21_2 : check .leaf (iP3 P0 I_r21_2 T_r21) = true := by decide +kernel
theorem w3_r21_2 : (iP4 P0 I_r21_2 T_r21).wf = true := by decide +kernel
theorem k3_r21_2 : check .leaf (iP4 P0 I_r21_2 T_r21) = true := by decide +kernel
theorem bx_r21_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_2 w0_r21_2 w1_r21_2 w2_r21_2 w3_r21_2 k0_r21_2 k1_r21_2 k2_r21_2 k3_r21_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_3 : Iv := ⟨(1/64), (1/32), (117/6250), (1227/25000), (3403/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_r21_3 : okI P0 I_r21_3 = true := by decide +kernel
theorem w0_r21_3 : (iP1 P0 I_r21_3 T_r21).wf = true := by decide +kernel
theorem k0_r21_3 : check .leaf (iP1 P0 I_r21_3 T_r21) = true := by decide +kernel
theorem w1_r21_3 : (iP2 P0 I_r21_3 T_r21).wf = true := by decide +kernel
theorem k1_r21_3 : check .leaf (iP2 P0 I_r21_3 T_r21) = true := by decide +kernel
theorem w2_r21_3 : (iP3 P0 I_r21_3 T_r21).wf = true := by decide +kernel
theorem k2_r21_3 : check .leaf (iP3 P0 I_r21_3 T_r21) = true := by decide +kernel
theorem w3_r21_3 : (iP4 P0 I_r21_3 T_r21).wf = true := by decide +kernel
theorem k3_r21_3 : check .leaf (iP4 P0 I_r21_3 T_r21) = true := by decide +kernel
theorem bx_r21_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_3 w0_r21_3 w1_r21_3 w2_r21_3 w3_r21_3 k0_r21_3 k1_r21_3 k2_r21_3 k3_r21_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_4 : Iv := ⟨(1/32), (1/16), (3711/100000), (9587/100000), (3347/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_r21_4 : okI P0 I_r21_4 = true := by decide +kernel
theorem w0_r21_4 : (iP1 P0 I_r21_4 T_r21).wf = true := by decide +kernel
theorem k0_r21_4 : check .leaf (iP1 P0 I_r21_4 T_r21) = true := by decide +kernel
theorem w1_r21_4 : (iP2 P0 I_r21_4 T_r21).wf = true := by decide +kernel
theorem k1_r21_4 : check .leaf (iP2 P0 I_r21_4 T_r21) = true := by decide +kernel
theorem w2_r21_4 : (iP3 P0 I_r21_4 T_r21).wf = true := by decide +kernel
theorem k2_r21_4 : check .leaf (iP3 P0 I_r21_4 T_r21) = true := by decide +kernel
theorem w3_r21_4 : (iP4 P0 I_r21_4 T_r21).wf = true := by decide +kernel
theorem k3_r21_4 : check .leaf (iP4 P0 I_r21_4 T_r21) = true := by decide +kernel
theorem bx_r21_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_4 w0_r21_4 w1_r21_4 w2_r21_4 w3_r21_4 k0_r21_4 k1_r21_4 k2_r21_4 k3_r21_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_5 : Iv := ⟨(1/16), (1/8), (7289/100000), (573/3125), (6483/50000), (13863/5000), (41589/20000), (29589/12500), (3/32)⟩
theorem ok_r21_5 : okI P0 I_r21_5 = true := by decide +kernel
theorem w0_r21_5 : (iP1 P0 I_r21_5 T_r21).wf = true := by decide +kernel
theorem k0_r21_5 : check .leaf (iP1 P0 I_r21_5 T_r21) = true := by decide +kernel
theorem w1_r21_5 : (iP2 P0 I_r21_5 T_r21).wf = true := by decide +kernel
theorem k1_r21_5 : check .leaf (iP2 P0 I_r21_5 T_r21) = true := by decide +kernel
theorem w2_r21_5 : (iP3 P0 I_r21_5 T_r21).wf = true := by decide +kernel
theorem k2_r21_5 : check .leaf (iP3 P0 I_r21_5 T_r21) = true := by decide +kernel
theorem w3_r21_5 : (iP4 P0 I_r21_5 T_r21).wf = true := by decide +kernel
theorem k3_r21_5 : check .leaf (iP4 P0 I_r21_5 T_r21) = true := by decide +kernel
theorem bx_r21_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_5 w0_r21_5 w1_r21_5 w2_r21_5 w3_r21_5 k0_r21_5 k1_r21_5 k2_r21_5 k3_r21_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_6 : Iv := ⟨(1/8), (1/4), (3521/25000), (1353/4000), (12221/50000), (41589/20000), (13863/10000), (167397/100000), (3/16)⟩
theorem ok_r21_6 : okI P0 I_r21_6 = true := by decide +kernel
theorem w0_r21_6 : (iP1 P0 I_r21_6 T_r21).wf = true := by decide +kernel
theorem k0_r21_6 : check .leaf (iP1 P0 I_r21_6 T_r21) = true := by decide +kernel
theorem w1_r21_6 : (iP2 P0 I_r21_6 T_r21).wf = true := by decide +kernel
theorem k1_r21_6 : check .leaf (iP2 P0 I_r21_6 T_r21) = true := by decide +kernel
theorem w2_r21_6 : (iP3 P0 I_r21_6 T_r21).wf = true := by decide +kernel
theorem k2_r21_6 : check .leaf (iP3 P0 I_r21_6 T_r21) = true := by decide +kernel
theorem w3_r21_6 : (iP4 P0 I_r21_6 T_r21).wf = true := by decide +kernel
theorem k3_r21_6 : check .leaf (iP4 P0 I_r21_6 T_r21) = true := by decide +kernel
theorem bx_r21_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_6 w0_r21_6 w1_r21_6 w2_r21_6 w3_r21_6 k0_r21_6 k1_r21_6 k2_r21_6 k3_r21_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_7 : Iv := ⟨(1/4), (1/2), (6607/25000), (11811/20000), (11017/25000), (13863/10000), (13863/20000), (49041/50000), (3/8)⟩
theorem ok_r21_7 : okI P0 I_r21_7 = true := by decide +kernel
theorem w0_r21_7 : (iP1 P0 I_r21_7 T_r21).wf = true := by decide +kernel
theorem k0_r21_7 : check .leaf (iP1 P0 I_r21_7 T_r21) = true := by decide +kernel
theorem w1_r21_7 : (iP2 P0 I_r21_7 T_r21).wf = true := by decide +kernel
theorem k1_r21_7 : check .leaf (iP2 P0 I_r21_7 T_r21) = true := by decide +kernel
theorem w2_r21_7 : (iP3 P0 I_r21_7 T_r21).wf = true := by decide +kernel
theorem k2_r21_7 : check .leaf (iP3 P0 I_r21_7 T_r21) = true := by decide +kernel
theorem w3_r21_7 : (iP4 P0 I_r21_7 T_r21).wf = true := by decide +kernel
theorem k3_r21_7 : check .leaf (iP4 P0 I_r21_7 T_r21) = true := by decide +kernel
theorem bx_r21_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_7 w0_r21_7 w1_r21_7 w2_r21_7 w3_r21_7 k0_r21_7 k1_r21_7 k2_r21_7 k3_r21_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_8 : Iv := ⟨(1/2), (3/4), (2957/6250), (15837/20000), (32257/50000), (13863/20000), (28769/100000), (47/100), (5/8)⟩
theorem ok_r21_8 : okI P0 I_r21_8 = true := by decide +kernel
theorem w0_r21_8 : (iP1 P0 I_r21_8 T_r21).wf = true := by decide +kernel
theorem k0_r21_8 : check .leaf (iP1 P0 I_r21_8 T_r21) = true := by decide +kernel
theorem w1_r21_8 : (iP2 P0 I_r21_8 T_r21).wf = true := by decide +kernel
theorem k1_r21_8 : check .leaf (iP2 P0 I_r21_8 T_r21) = true := by decide +kernel
theorem w2_r21_8 : (iP3 P0 I_r21_8 T_r21).wf = true := by decide +kernel
theorem k2_r21_8 : check .leaf (iP3 P0 I_r21_8 T_r21) = true := by decide +kernel
theorem w3_r21_8 : (iP4 P0 I_r21_8 T_r21).wf = true := by decide +kernel
theorem k3_r21_8 : check .leaf (iP4 P0 I_r21_8 T_r21) = true := by decide +kernel
theorem bx_r21_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_8 w0_r21_8 w1_r21_8 w2_r21_8 w3_r21_8 k0_r21_8 k1_r21_8 k2_r21_8 k3_r21_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_9 : Iv := ⟨(3/4), (1), (64579/100000), (47967/50000), (40741/50000), (28769/100000), (0), (0), (1)⟩
theorem ok_r21_9 : okI P0 I_r21_9 = true := by decide +kernel
theorem w0_r21_9 : (iP1 P0 I_r21_9 T_r21).wf = true := by decide +kernel
theorem k0_r21_9 : check .leaf (iP1 P0 I_r21_9 T_r21) = true := by decide +kernel
theorem w1_r21_9 : (iP2 P0 I_r21_9 T_r21).wf = true := by decide +kernel
theorem k1_r21_9 : check .leaf (iP2 P0 I_r21_9 T_r21) = true := by decide +kernel
theorem w2_r21_9 : (iP3 P0 I_r21_9 T_r21).wf = true := by decide +kernel
theorem k2_r21_9 : check .leaf (iP3 P0 I_r21_9 T_r21) = true := by decide +kernel
theorem w3_r21_9 : (iP4 P0 I_r21_9 T_r21).wf = true := by decide +kernel
theorem k3_r21_9 : check .leaf (iP4 P0 I_r21_9 T_r21) = true := by decide +kernel
theorem bx_r21_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_9 w0_r21_9 w1_r21_9 w2_r21_9 w3_r21_9 k0_r21_9 k1_r21_9 k2_r21_9 k3_r21_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_0 : Iv := ⟨(0), (1/256), (0), (313/50000), (63/20000), (0), (277259/50000), (554517/100000), (1)⟩
theorem ok_a31_0 : okT P0 I_a31_0 = true := by decide +kernel
theorem w0_a31_0 : (tP1 P0 I_a31_0 T_a31).wf = true := by decide +kernel
theorem k0_a31_0 : check .leaf (tP1 P0 I_a31_0 T_a31) = true := by decide +kernel
theorem w1_a31_0 : (tP2 P0 I_a31_0 T_a31).wf = true := by decide +kernel
theorem k1_a31_0 : check .leaf (tP2 P0 I_a31_0 T_a31) = true := by decide +kernel
theorem w2_a31_0 : (tP3 P0 I_a31_0 T_a31).wf = true := by decide +kernel
theorem k2_a31_0 : check .leaf (tP3 P0 I_a31_0 T_a31) = true := by decide +kernel
theorem w3_a31_0 : (tP4 P0 I_a31_0 T_a31).wf = true := by decide +kernel
theorem k3_a31_0 : check .leaf (tP4 P0 I_a31_0 T_a31) = true := by decide +kernel
theorem bx_a31_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_a31_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  tail_sound ok_a31_0 w0_a31_0 w1_a31_0 w2_a31_0 w3_a31_0 k0_a31_0 k1_a31_0 k2_a31_0 k3_a31_0 M lo hi Y0 he1 x0 x1 hr
def I_a31_1 : Iv := ⟨(1/256), (1/128), (471/100000), (1249/100000), (431/50000), (277259/50000), (121301/25000), (513971/100000), (3/512)⟩
theorem ok_a31_1 : okI P0 I_a31_1 = true := by decide +kernel
theorem w0_a31_1 : (iP1 P0 I_a31_1 T_a31).wf = true := by decide +kernel
theorem k0_a31_1 : check .leaf (iP1 P0 I_a31_1 T_a31) = true := by decide +kernel
theorem w1_a31_1 : (iP2 P0 I_a31_1 T_a31).wf = true := by decide +kernel
theorem k1_a31_1 : check .leaf (iP2 P0 I_a31_1 T_a31) = true := by decide +kernel
theorem w2_a31_1 : (iP3 P0 I_a31_1 T_a31).wf = true := by decide +kernel
theorem k2_a31_1 : check .leaf (iP3 P0 I_a31_1 T_a31) = true := by decide +kernel
theorem w3_a31_1 : (iP4 P0 I_a31_1 T_a31).wf = true := by decide +kernel
theorem k3_a31_1 : check .leaf (iP4 P0 I_a31_1 T_a31) = true := by decide +kernel
theorem bx_a31_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_1 w0_a31_1 w1_a31_1 w2_a31_1 w3_a31_1 k0_a31_1 k1_a31_1 k2_a31_1 k3_a31_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_2 : Iv := ⟨(1/128), (1/64), (47/5000), (621/25000), (429/25000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_a31_2 : okI P0 I_a31_2 = true := by decide +kernel
theorem w0_a31_2 : (iP1 P0 I_a31_2 T_a31).wf = true := by decide +kernel
theorem k0_a31_2 : check .leaf (iP1 P0 I_a31_2 T_a31) = true := by decide +kernel
theorem w1_a31_2 : (iP2 P0 I_a31_2 T_a31).wf = true := by decide +kernel
theorem k1_a31_2 : check .leaf (iP2 P0 I_a31_2 T_a31) = true := by decide +kernel
theorem w2_a31_2 : (iP3 P0 I_a31_2 T_a31).wf = true := by decide +kernel
theorem k2_a31_2 : check .leaf (iP3 P0 I_a31_2 T_a31) = true := by decide +kernel
theorem w3_a31_2 : (iP4 P0 I_a31_2 T_a31).wf = true := by decide +kernel
theorem k3_a31_2 : check .leaf (iP4 P0 I_a31_2 T_a31) = true := by decide +kernel
theorem bx_a31_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_2 w0_a31_2 w1_a31_2 w2_a31_2 w3_a31_2 k0_a31_2 k1_a31_2 k2_a31_2 k3_a31_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_3 : Iv := ⟨(1/64), (1/32), (117/6250), (1227/25000), (3403/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_a31_3 : okI P0 I_a31_3 = true := by decide +kernel
theorem w0_a31_3 : (iP1 P0 I_a31_3 T_a31).wf = true := by decide +kernel
theorem k0_a31_3 : check .leaf (iP1 P0 I_a31_3 T_a31) = true := by decide +kernel
theorem w1_a31_3 : (iP2 P0 I_a31_3 T_a31).wf = true := by decide +kernel
theorem k1_a31_3 : check .leaf (iP2 P0 I_a31_3 T_a31) = true := by decide +kernel
theorem w2_a31_3 : (iP3 P0 I_a31_3 T_a31).wf = true := by decide +kernel
theorem k2_a31_3 : check .leaf (iP3 P0 I_a31_3 T_a31) = true := by decide +kernel
theorem w3_a31_3 : (iP4 P0 I_a31_3 T_a31).wf = true := by decide +kernel
theorem k3_a31_3 : check .leaf (iP4 P0 I_a31_3 T_a31) = true := by decide +kernel
theorem bx_a31_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_3 w0_a31_3 w1_a31_3 w2_a31_3 w3_a31_3 k0_a31_3 k1_a31_3 k2_a31_3 k3_a31_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_4 : Iv := ⟨(1/32), (1/16), (3711/100000), (9587/100000), (3347/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_a31_4 : okI P0 I_a31_4 = true := by decide +kernel
theorem w0_a31_4 : (iP1 P0 I_a31_4 T_a31).wf = true := by decide +kernel
theorem k0_a31_4 : check (.cut 2 .leaf .leaf) (iP1 P0 I_a31_4 T_a31) = true := by decide +kernel
theorem w1_a31_4 : (iP2 P0 I_a31_4 T_a31).wf = true := by decide +kernel
theorem k1_a31_4 : check (.cut 2 .leaf .leaf) (iP2 P0 I_a31_4 T_a31) = true := by decide +kernel
theorem w2_a31_4 : (iP3 P0 I_a31_4 T_a31).wf = true := by decide +kernel
theorem k2_a31_4 : check .leaf (iP3 P0 I_a31_4 T_a31) = true := by decide +kernel
theorem w3_a31_4 : (iP4 P0 I_a31_4 T_a31).wf = true := by decide +kernel
theorem k3_a31_4 : check .leaf (iP4 P0 I_a31_4 T_a31) = true := by decide +kernel
theorem bx_a31_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_4 w0_a31_4 w1_a31_4 w2_a31_4 w3_a31_4 k0_a31_4 k1_a31_4 k2_a31_4 k3_a31_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_5 : Iv := ⟨(1/16), (3/32), (7289/100000), (14057/100000), (2683/25000), (13863/5000), (236713/100000), (7967/3125), (5/64)⟩
theorem ok_a31_5 : okI P0 I_a31_5 = true := by decide +kernel
theorem w0_a31_5 : (iP1 P0 I_a31_5 T_a31).wf = true := by decide +kernel
theorem k0_a31_5 : check (.cut 2 .leaf .leaf) (iP1 P0 I_a31_5 T_a31) = true := by decide +kernel
theorem w1_a31_5 : (iP2 P0 I_a31_5 T_a31).wf = true := by decide +kernel
theorem k1_a31_5 : check (.cut 2 .leaf .leaf) (iP2 P0 I_a31_5 T_a31) = true := by decide +kernel
theorem w2_a31_5 : (iP3 P0 I_a31_5 T_a31).wf = true := by decide +kernel
theorem k2_a31_5 : check .leaf (iP3 P0 I_a31_5 T_a31) = true := by decide +kernel
theorem w3_a31_5 : (iP4 P0 I_a31_5 T_a31).wf = true := by decide +kernel
theorem k3_a31_5 : check (.cut 1 .leaf .leaf) (iP4 P0 I_a31_5 T_a31) = true := by decide +kernel
theorem bx_a31_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_5 w0_a31_5 w1_a31_5 w2_a31_5 w3_a31_5 k0_a31_5 k1_a31_5 k2_a31_5 k3_a31_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_6 : Iv := ⟨(3/32), (1/8), (2149/20000), (573/3125), (14613/100000), (236713/100000), (41589/20000), (221297/100000), (7/64)⟩
theorem ok_a31_6 : okI P0 I_a31_6 = true := by decide +kernel
theorem w0_a31_6 : (iP1 P0 I_a31_6 T_a31).wf = true := by decide +kernel
theorem k0_a31_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a31_6 T_a31) = true := by decide +kernel
theorem w1_a31_6 : (iP2 P0 I_a31_6 T_a31).wf = true := by decide +kernel
theorem k1_a31_6 : check (.cut 2 .leaf .leaf) (iP2 P0 I_a31_6 T_a31) = true := by decide +kernel
theorem w2_a31_6 : (iP3 P0 I_a31_6 T_a31).wf = true := by decide +kernel
theorem k2_a31_6 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a31_6 T_a31) = true := by decide +kernel
theorem w3_a31_6 : (iP4 P0 I_a31_6 T_a31).wf = true := by decide +kernel
theorem k3_a31_6 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a31_6 T_a31) = true := by decide +kernel
theorem bx_a31_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_6 w0_a31_6 w1_a31_6 w2_a31_6 w3_a31_6 k0_a31_6 k1_a31_6 k2_a31_6 k3_a31_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_7 : Iv := ⟨(1/8), (5/32), (3521/25000), (22439/100000), (367/2000), (41589/20000), (18563/10000), (39233/20000), (9/64)⟩
theorem ok_a31_7 : okI P0 I_a31_7 = true := by decide +kernel
theorem w0_a31_7 : (iP1 P0 I_a31_7 T_a31).wf = true := by decide +kernel
theorem k0_a31_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a31_7 T_a31) = true := by decide +kernel
theorem w1_a31_7 : (iP2 P0 I_a31_7 T_a31).wf = true := by decide +kernel
theorem k1_a31_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_a31_7 T_a31) = true := by decide +kernel
theorem w2_a31_7 : (iP3 P0 I_a31_7 T_a31).wf = true := by decide +kernel
theorem k2_a31_7 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a31_7 T_a31) = true := by decide +kernel
theorem w3_a31_7 : (iP4 P0 I_a31_7 T_a31).wf = true := by decide +kernel
theorem k3_a31_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_a31_7 T_a31) = true := by decide +kernel
theorem bx_a31_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_7 w0_a31_7 w1_a31_7 w2_a31_7 w3_a31_7 k0_a31_7 k1_a31_7 k2_a31_7 k3_a31_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_8 : Iv := ⟨(5/32), (3/16), (4329/25000), (1319/5000), (686/3125), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_a31_8 : okI P0 I_a31_8 = true := by decide +kernel
theorem w0_a31_8 : (iP1 P0 I_a31_8 T_a31).wf = true := by decide +kernel
theorem k0_a31_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a31_8 T_a31) = true := by decide +kernel
theorem w1_a31_8 : (iP2 P0 I_a31_8 T_a31).wf = true := by decide +kernel
theorem k1_a31_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_a31_8 T_a31) = true := by decide +kernel
theorem w2_a31_8 : (iP3 P0 I_a31_8 T_a31).wf = true := by decide +kernel
theorem k2_a31_8 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a31_8 T_a31) = true := by decide +kernel
theorem w3_a31_8 : (iP4 P0 I_a31_8 T_a31).wf = true := by decide +kernel
theorem k3_a31_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_a31_8 T_a31) = true := by decide +kernel
theorem bx_a31_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_8 w0_a31_8 w1_a31_8 w2_a31_8 w3_a31_8 k0_a31_8 k1_a31_8 k2_a31_8 k3_a31_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_9 : Iv := ⟨(3/16), (1/4), (10223/50000), (1353/4000), (27361/100000), (83699/50000), (13863/10000), (75991/50000), (7/32)⟩
theorem ok_a31_9 : okI P0 I_a31_9 = true := by decide +kernel
theorem w0_a31_9 : (iP1 P0 I_a31_9 T_a31).wf = true := by decide +kernel
theorem k0_a31_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a31_9 T_a31) = true := by decide +kernel
theorem w1_a31_9 : (iP2 P0 I_a31_9 T_a31).wf = true := by decide +kernel
theorem k1_a31_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_a31_9 T_a31) = true := by decide +kernel
theorem w2_a31_9 : (iP3 P0 I_a31_9 T_a31).wf = true := by decide +kernel
theorem k2_a31_9 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a31_9 T_a31) = true := by decide +kernel
theorem w3_a31_9 : (iP4 P0 I_a31_9 T_a31).wf = true := by decide +kernel
theorem k3_a31_9 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a31_9 T_a31) = true := by decide +kernel
theorem bx_a31_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_9 w0_a31_9 w1_a31_9 w2_a31_9 w3_a31_9 k0_a31_9 k1_a31_9 k2_a31_9 k3_a31_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_10 : Iv := ⟨(1/4), (1/2), (6607/25000), (11811/20000), (11017/25000), (13863/10000), (13863/20000), (49041/50000), (3/8)⟩
theorem ok_a31_10 : okI P0 I_a31_10 = true := by decide +kernel
theorem w0_a31_10 : (iP1 P0 I_a31_10 T_a31).wf = true := by decide +kernel
theorem k0_a31_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a31_10 T_a31) = true := by decide +kernel
theorem w1_a31_10 : (iP2 P0 I_a31_10 T_a31).wf = true := by decide +kernel
theorem k1_a31_10 : check (.cut 2 (.cut 1 .leaf .leaf) .leaf) (iP2 P0 I_a31_10 T_a31) = true := by decide +kernel
theorem w2_a31_10 : (iP3 P0 I_a31_10 T_a31).wf = true := by decide +kernel
theorem k2_a31_10 : check .leaf (iP3 P0 I_a31_10 T_a31) = true := by decide +kernel
theorem w3_a31_10 : (iP4 P0 I_a31_10 T_a31).wf = true := by decide +kernel
theorem k3_a31_10 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a31_10 T_a31) = true := by decide +kernel
theorem bx_a31_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_10 w0_a31_10 w1_a31_10 w2_a31_10 w3_a31_10 k0_a31_10 k1_a31_10 k2_a31_10 k3_a31_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_11 : Iv := ⟨(1/2), (3/4), (2957/6250), (15837/20000), (32257/50000), (13863/20000), (28769/100000), (47/100), (5/8)⟩
theorem ok_a31_11 : okI P0 I_a31_11 = true := by decide +kernel
theorem w0_a31_11 : (iP1 P0 I_a31_11 T_a31).wf = true := by decide +kernel
theorem k0_a31_11 : check .leaf (iP1 P0 I_a31_11 T_a31) = true := by decide +kernel
theorem w1_a31_11 : (iP2 P0 I_a31_11 T_a31).wf = true := by decide +kernel
theorem k1_a31_11 : check .leaf (iP2 P0 I_a31_11 T_a31) = true := by decide +kernel
theorem w2_a31_11 : (iP3 P0 I_a31_11 T_a31).wf = true := by decide +kernel
theorem k2_a31_11 : check .leaf (iP3 P0 I_a31_11 T_a31) = true := by decide +kernel
theorem w3_a31_11 : (iP4 P0 I_a31_11 T_a31).wf = true := by decide +kernel
theorem k3_a31_11 : check .leaf (iP4 P0 I_a31_11 T_a31) = true := by decide +kernel
theorem bx_a31_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_11 w0_a31_11 w1_a31_11 w2_a31_11 w3_a31_11 k0_a31_11 k1_a31_11 k2_a31_11 k3_a31_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_12 : Iv := ⟨(3/4), (1), (64579/100000), (47967/50000), (40741/50000), (28769/100000), (0), (0), (1)⟩
theorem ok_a31_12 : okI P0 I_a31_12 = true := by decide +kernel
theorem w0_a31_12 : (iP1 P0 I_a31_12 T_a31).wf = true := by decide +kernel
theorem k0_a31_12 : check .leaf (iP1 P0 I_a31_12 T_a31) = true := by decide +kernel
theorem w1_a31_12 : (iP2 P0 I_a31_12 T_a31).wf = true := by decide +kernel
theorem k1_a31_12 : check .leaf (iP2 P0 I_a31_12 T_a31) = true := by decide +kernel
theorem w2_a31_12 : (iP3 P0 I_a31_12 T_a31).wf = true := by decide +kernel
theorem k2_a31_12 : check .leaf (iP3 P0 I_a31_12 T_a31) = true := by decide +kernel
theorem w3_a31_12 : (iP4 P0 I_a31_12 T_a31).wf = true := by decide +kernel
theorem k3_a31_12 : check .leaf (iP4 P0 I_a31_12 T_a31) = true := by decide +kernel
theorem bx_a31_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_12 w0_a31_12 w1_a31_12 w2_a31_12 w3_a31_12 k0_a31_12 k1_a31_12 k2_a31_12 k3_a31_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_0 : Iv := ⟨(0), (1/256), (0), (313/50000), (63/20000), (0), (277259/50000), (554517/100000), (1)⟩
theorem ok_b31_0 : okT P0 I_b31_0 = true := by decide +kernel
theorem w0_b31_0 : (tP1 P0 I_b31_0 T_b31).wf = true := by decide +kernel
theorem k0_b31_0 : check .leaf (tP1 P0 I_b31_0 T_b31) = true := by decide +kernel
theorem w1_b31_0 : (tP2 P0 I_b31_0 T_b31).wf = true := by decide +kernel
theorem k1_b31_0 : check .leaf (tP2 P0 I_b31_0 T_b31) = true := by decide +kernel
theorem w2_b31_0 : (tP3 P0 I_b31_0 T_b31).wf = true := by decide +kernel
theorem k2_b31_0 : check .leaf (tP3 P0 I_b31_0 T_b31) = true := by decide +kernel
theorem w3_b31_0 : (tP4 P0 I_b31_0 T_b31).wf = true := by decide +kernel
theorem k3_b31_0 : check .leaf (tP4 P0 I_b31_0 T_b31) = true := by decide +kernel
theorem bx_b31_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_b31_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  tail_sound ok_b31_0 w0_b31_0 w1_b31_0 w2_b31_0 w3_b31_0 k0_b31_0 k1_b31_0 k2_b31_0 k3_b31_0 M lo hi Y0 he1 x0 x1 hr
def I_b31_1 : Iv := ⟨(1/256), (1/128), (471/100000), (1249/100000), (431/50000), (277259/50000), (121301/25000), (513971/100000), (3/512)⟩
theorem ok_b31_1 : okI P0 I_b31_1 = true := by decide +kernel
theorem w0_b31_1 : (iP1 P0 I_b31_1 T_b31).wf = true := by decide +kernel
theorem k0_b31_1 : check .leaf (iP1 P0 I_b31_1 T_b31) = true := by decide +kernel
theorem w1_b31_1 : (iP2 P0 I_b31_1 T_b31).wf = true := by decide +kernel
theorem k1_b31_1 : check .leaf (iP2 P0 I_b31_1 T_b31) = true := by decide +kernel
theorem w2_b31_1 : (iP3 P0 I_b31_1 T_b31).wf = true := by decide +kernel
theorem k2_b31_1 : check .leaf (iP3 P0 I_b31_1 T_b31) = true := by decide +kernel
theorem w3_b31_1 : (iP4 P0 I_b31_1 T_b31).wf = true := by decide +kernel
theorem k3_b31_1 : check .leaf (iP4 P0 I_b31_1 T_b31) = true := by decide +kernel
theorem bx_b31_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_1 w0_b31_1 w1_b31_1 w2_b31_1 w3_b31_1 k0_b31_1 k1_b31_1 k2_b31_1 k3_b31_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_2 : Iv := ⟨(1/128), (1/64), (47/5000), (621/25000), (429/25000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_b31_2 : okI P0 I_b31_2 = true := by decide +kernel
theorem w0_b31_2 : (iP1 P0 I_b31_2 T_b31).wf = true := by decide +kernel
theorem k0_b31_2 : check .leaf (iP1 P0 I_b31_2 T_b31) = true := by decide +kernel
theorem w1_b31_2 : (iP2 P0 I_b31_2 T_b31).wf = true := by decide +kernel
theorem k1_b31_2 : check .leaf (iP2 P0 I_b31_2 T_b31) = true := by decide +kernel
theorem w2_b31_2 : (iP3 P0 I_b31_2 T_b31).wf = true := by decide +kernel
theorem k2_b31_2 : check .leaf (iP3 P0 I_b31_2 T_b31) = true := by decide +kernel
theorem w3_b31_2 : (iP4 P0 I_b31_2 T_b31).wf = true := by decide +kernel
theorem k3_b31_2 : check .leaf (iP4 P0 I_b31_2 T_b31) = true := by decide +kernel
theorem bx_b31_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_2 w0_b31_2 w1_b31_2 w2_b31_2 w3_b31_2 k0_b31_2 k1_b31_2 k2_b31_2 k3_b31_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_3 : Iv := ⟨(1/64), (1/32), (117/6250), (1227/25000), (3403/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_b31_3 : okI P0 I_b31_3 = true := by decide +kernel
theorem w0_b31_3 : (iP1 P0 I_b31_3 T_b31).wf = true := by decide +kernel
theorem k0_b31_3 : check .leaf (iP1 P0 I_b31_3 T_b31) = true := by decide +kernel
theorem w1_b31_3 : (iP2 P0 I_b31_3 T_b31).wf = true := by decide +kernel
theorem k1_b31_3 : check .leaf (iP2 P0 I_b31_3 T_b31) = true := by decide +kernel
theorem w2_b31_3 : (iP3 P0 I_b31_3 T_b31).wf = true := by decide +kernel
theorem k2_b31_3 : check .leaf (iP3 P0 I_b31_3 T_b31) = true := by decide +kernel
theorem w3_b31_3 : (iP4 P0 I_b31_3 T_b31).wf = true := by decide +kernel
theorem k3_b31_3 : check .leaf (iP4 P0 I_b31_3 T_b31) = true := by decide +kernel
theorem bx_b31_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_3 w0_b31_3 w1_b31_3 w2_b31_3 w3_b31_3 k0_b31_3 k1_b31_3 k2_b31_3 k3_b31_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_4 : Iv := ⟨(1/32), (1/16), (3711/100000), (9587/100000), (3347/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_b31_4 : okI P0 I_b31_4 = true := by decide +kernel
theorem w0_b31_4 : (iP1 P0 I_b31_4 T_b31).wf = true := by decide +kernel
theorem k0_b31_4 : check (.cut 2 .leaf .leaf) (iP1 P0 I_b31_4 T_b31) = true := by decide +kernel
theorem w1_b31_4 : (iP2 P0 I_b31_4 T_b31).wf = true := by decide +kernel
theorem k1_b31_4 : check (.cut 2 .leaf .leaf) (iP2 P0 I_b31_4 T_b31) = true := by decide +kernel
theorem w2_b31_4 : (iP3 P0 I_b31_4 T_b31).wf = true := by decide +kernel
theorem k2_b31_4 : check .leaf (iP3 P0 I_b31_4 T_b31) = true := by decide +kernel
theorem w3_b31_4 : (iP4 P0 I_b31_4 T_b31).wf = true := by decide +kernel
theorem k3_b31_4 : check .leaf (iP4 P0 I_b31_4 T_b31) = true := by decide +kernel
theorem bx_b31_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_4 w0_b31_4 w1_b31_4 w2_b31_4 w3_b31_4 k0_b31_4 k1_b31_4 k2_b31_4 k3_b31_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_5 : Iv := ⟨(1/16), (3/32), (7289/100000), (14057/100000), (2683/25000), (13863/5000), (236713/100000), (7967/3125), (5/64)⟩
theorem ok_b31_5 : okI P0 I_b31_5 = true := by decide +kernel
theorem w0_b31_5 : (iP1 P0 I_b31_5 T_b31).wf = true := by decide +kernel
theorem k0_b31_5 : check (.cut 2 .leaf .leaf) (iP1 P0 I_b31_5 T_b31) = true := by decide +kernel
theorem w1_b31_5 : (iP2 P0 I_b31_5 T_b31).wf = true := by decide +kernel
theorem k1_b31_5 : check (.cut 2 .leaf .leaf) (iP2 P0 I_b31_5 T_b31) = true := by decide +kernel
theorem w2_b31_5 : (iP3 P0 I_b31_5 T_b31).wf = true := by decide +kernel
theorem k2_b31_5 : check .leaf (iP3 P0 I_b31_5 T_b31) = true := by decide +kernel
theorem w3_b31_5 : (iP4 P0 I_b31_5 T_b31).wf = true := by decide +kernel
theorem k3_b31_5 : check (.cut 2 .leaf .leaf) (iP4 P0 I_b31_5 T_b31) = true := by decide +kernel
theorem bx_b31_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_5 w0_b31_5 w1_b31_5 w2_b31_5 w3_b31_5 k0_b31_5 k1_b31_5 k2_b31_5 k3_b31_5 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Low

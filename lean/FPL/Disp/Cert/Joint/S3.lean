import FPL.Disp.Joint.Pieces

/-!
# 5.6(a) (data): displacement, piece S3

`λ` in `[1, 9/5]`, `θ ≤ 111/200`.

S is claimed, not established.
-/

namespace FPL.Disp.Joint.PS3
open FPL
set_option maxRecDepth 100000
def P : Par := ⟨200, 160, 200, 111, false, 1, 256⟩
def H : Tbl := [[56317, -3511], [-19300, 11746]]
def al : Tbl := [[21001, -2988], [10379, 1863]]
def g : Tbl := [[-74087, 6681], [-27269, -10370], [-471, 1353]]
def th : Tbl := [[28670, -2841], [38208, -4540], [9920, -1780]]
def tl_m1 : Tl :=
  { e1 := 1, Y1 := 554517, h := 554518, cEY := 2167,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m1_0 : Iv :=
  { e0 := 1, e1 := 8, h0 := 554518, h1 := 346574, cm := some 404110,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m1_1 : Iv :=
  { e0 := 8, e1 := 16, h0 := 346574, h1 := 277259, cm := some 306027,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m1_2 : Iv :=
  { e0 := 16, e1 := 24, h0 := 277259, h1 := 236713, cm := some 254944,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m1_3 : Iv :=
  { e0 := 24, e1 := 32, h0 := 236713, h1 := 207945, cm := some 221297,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m1_4 : Iv :=
  { e0 := 32, e1 := 40, h0 := 207945, h1 := 185630, cm := some 196165,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m1_5 : Iv :=
  { e0 := 40, e1 := 48, h0 := 185630, h1 := 167398, cm := some 176098,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := (.cut 1 .leaf .leaf) }
def iv_m1_6 : Iv :=
  { e0 := 48, e1 := 56, h0 := 167398, h1 := 151983, cm := some 159393,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m1_7 : Iv :=
  { e0 := 56, e1 := 64, h0 := 151983, h1 := 138630, cm := some 145083,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m1_8 : Iv :=
  { e0 := 64, e1 := 80, h0 := 138630, h1 := 116316, cm := some 126851,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m1_9 : Iv :=
  { e0 := 80, e1 := 96, h0 := 116316, h1 := 98083, cm := some 106784,
    t1 := .leaf,
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf .leaf) }
def iv_m1_10 : Iv :=
  { e0 := 96, e1 := 112, h0 := 98083, h1 := 82668, cm := some 90078,
    t1 := .leaf,
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf .leaf) }
def iv_m1_11 : Iv :=
  { e0 := 112, e1 := 128, h0 := 82668, h1 := 69315, cm := some 75768,
    t1 := .leaf,
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf .leaf) }
def iv_m1_12 : Iv :=
  { e0 := 128, e1 := 160, h0 := 69315, h1 := 47001, cm := some 57536,
    t1 := .leaf,
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf .leaf) }
def iv_m1_13 : Iv :=
  { e0 := 160, e1 := 192, h0 := 47001, h1 := 28769, cm := some 37469,
    t1 := .leaf,
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf .leaf) }
def iv_m1_14 : Iv :=
  { e0 := 192, e1 := 208, h0 := 28769, h1 := 20764, cm := some 24686,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m1_15 : Iv :=
  { e0 := 208, e1 := 224, h0 := 20764, h1 := 13354, cm := some 16989,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m1_16 : Iv :=
  { e0 := 224, e1 := 240, h0 := 13354, h1 := 6454, cm := some 9844,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m1_17 : Iv :=
  { e0 := 240, e1 := 256, h0 := 6454, h1 := 0, cm := none,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def ivs_m1 : List Iv := [iv_m1_0, iv_m1_1, iv_m1_2, iv_m1_3, iv_m1_4, iv_m1_5, iv_m1_6, iv_m1_7, iv_m1_8, iv_m1_9, iv_m1_10, iv_m1_11, iv_m1_12, iv_m1_13, iv_m1_14, iv_m1_15, iv_m1_16, iv_m1_17]
def ty_m1 : Typ := tyS al g H th true
theorem tail_m1 : checkTl P ty_m1 tl_m1 = true := by decide +kernel
theorem chain_m1 : chain P.N tl_m1.e1 ivs_m1 = true := by decide +kernel
theorem ok_iv_m1_0 : checkIv P ty_m1 iv_m1_0 = true := by decide +kernel
theorem ok_iv_m1_1 : checkIv P ty_m1 iv_m1_1 = true := by decide +kernel
theorem ok_iv_m1_2 : checkIv P ty_m1 iv_m1_2 = true := by decide +kernel
theorem ok_iv_m1_3 : checkIv P ty_m1 iv_m1_3 = true := by decide +kernel
theorem ok_iv_m1_4 : checkIv P ty_m1 iv_m1_4 = true := by decide +kernel
theorem ok_iv_m1_5 : checkIv P ty_m1 iv_m1_5 = true := by decide +kernel
theorem ok_iv_m1_6 : checkIv P ty_m1 iv_m1_6 = true := by decide +kernel
theorem ok_iv_m1_7 : checkIv P ty_m1 iv_m1_7 = true := by decide +kernel
theorem ok_iv_m1_8 : checkIv P ty_m1 iv_m1_8 = true := by decide +kernel
theorem ok_iv_m1_9 : checkIv P ty_m1 iv_m1_9 = true := by decide +kernel
theorem ok_iv_m1_10 : checkIv P ty_m1 iv_m1_10 = true := by decide +kernel
theorem ok_iv_m1_11 : checkIv P ty_m1 iv_m1_11 = true := by decide +kernel
theorem ok_iv_m1_12 : checkIv P ty_m1 iv_m1_12 = true := by decide +kernel
theorem ok_iv_m1_13 : checkIv P ty_m1 iv_m1_13 = true := by decide +kernel
theorem ok_iv_m1_14 : checkIv P ty_m1 iv_m1_14 = true := by decide +kernel
theorem ok_iv_m1_15 : checkIv P ty_m1 iv_m1_15 = true := by decide +kernel
theorem ok_iv_m1_16 : checkIv P ty_m1 iv_m1_16 = true := by decide +kernel
theorem ok_iv_m1_17 : checkIv P ty_m1 iv_m1_17 = true := by decide +kernel
theorem all_m1 : checkAll P ty_m1 tl_m1 ivs_m1 = true := by
  unfold checkAll ivs_m1
  rw [tail_m1, show chain P.N tl_m1.e1 [iv_m1_0, iv_m1_1, iv_m1_2, iv_m1_3, iv_m1_4, iv_m1_5, iv_m1_6, iv_m1_7, iv_m1_8, iv_m1_9, iv_m1_10, iv_m1_11, iv_m1_12, iv_m1_13, iv_m1_14, iv_m1_15, iv_m1_16, iv_m1_17] = true from chain_m1]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, ok_iv_m1_0, ok_iv_m1_1, ok_iv_m1_2, ok_iv_m1_3, ok_iv_m1_4, ok_iv_m1_5, ok_iv_m1_6, ok_iv_m1_7, ok_iv_m1_8, ok_iv_m1_9, ok_iv_m1_10, ok_iv_m1_11, ok_iv_m1_12, ok_iv_m1_13, ok_iv_m1_14, ok_iv_m1_15, ok_iv_m1_16, ok_iv_m1_17]
def tl_m2 : Tl :=
  { e1 := 1, Y1 := 554517, h := 554518, cEY := 2167,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_0 : Iv :=
  { e0 := 1, e1 := 8, h0 := 554518, h1 := 346574, cm := some 404110,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_1 : Iv :=
  { e0 := 8, e1 := 16, h0 := 346574, h1 := 277259, cm := some 306027,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_2 : Iv :=
  { e0 := 16, e1 := 24, h0 := 277259, h1 := 236713, cm := some 254944,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_3 : Iv :=
  { e0 := 24, e1 := 32, h0 := 236713, h1 := 207945, cm := some 221297,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_4 : Iv :=
  { e0 := 32, e1 := 40, h0 := 207945, h1 := 185630, cm := some 196165,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_5 : Iv :=
  { e0 := 40, e1 := 48, h0 := 185630, h1 := 167398, cm := some 176098,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_6 : Iv :=
  { e0 := 48, e1 := 56, h0 := 167398, h1 := 151983, cm := some 159393,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_7 : Iv :=
  { e0 := 56, e1 := 64, h0 := 151983, h1 := 138630, cm := some 145083,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_8 : Iv :=
  { e0 := 64, e1 := 80, h0 := 138630, h1 := 116316, cm := some 126851,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_9 : Iv :=
  { e0 := 80, e1 := 96, h0 := 116316, h1 := 98083, cm := some 106784,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_10 : Iv :=
  { e0 := 96, e1 := 112, h0 := 98083, h1 := 82668, cm := some 90078,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_11 : Iv :=
  { e0 := 112, e1 := 128, h0 := 82668, h1 := 69315, cm := some 75768,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_12 : Iv :=
  { e0 := 128, e1 := 160, h0 := 69315, h1 := 47001, cm := some 57536,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_13 : Iv :=
  { e0 := 160, e1 := 192, h0 := 47001, h1 := 28769, cm := some 37469,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_14 : Iv :=
  { e0 := 192, e1 := 208, h0 := 28769, h1 := 20764, cm := some 24686,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_15 : Iv :=
  { e0 := 208, e1 := 224, h0 := 20764, h1 := 13354, cm := some 16989,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_m2_16 : Iv :=
  { e0 := 224, e1 := 240, h0 := 13354, h1 := 6454, cm := some 9844,
    t1 := .leaf,
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf .leaf) }
def iv_m2_17 : Iv :=
  { e0 := 240, e1 := 256, h0 := 6454, h1 := 0, cm := none,
    t1 := (.cut 2 .leaf (.cut 2 .leaf .leaf)),
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf .leaf) }
def ivs_m2 : List Iv := [iv_m2_0, iv_m2_1, iv_m2_2, iv_m2_3, iv_m2_4, iv_m2_5, iv_m2_6, iv_m2_7, iv_m2_8, iv_m2_9, iv_m2_10, iv_m2_11, iv_m2_12, iv_m2_13, iv_m2_14, iv_m2_15, iv_m2_16, iv_m2_17]
def ty_m2 : Typ := tyS al g H th false
theorem tail_m2 : checkTl P ty_m2 tl_m2 = true := by decide +kernel
theorem chain_m2 : chain P.N tl_m2.e1 ivs_m2 = true := by decide +kernel
theorem ok_iv_m2_0 : checkIv P ty_m2 iv_m2_0 = true := by decide +kernel
theorem ok_iv_m2_1 : checkIv P ty_m2 iv_m2_1 = true := by decide +kernel
theorem ok_iv_m2_2 : checkIv P ty_m2 iv_m2_2 = true := by decide +kernel
theorem ok_iv_m2_3 : checkIv P ty_m2 iv_m2_3 = true := by decide +kernel
theorem ok_iv_m2_4 : checkIv P ty_m2 iv_m2_4 = true := by decide +kernel
theorem ok_iv_m2_5 : checkIv P ty_m2 iv_m2_5 = true := by decide +kernel
theorem ok_iv_m2_6 : checkIv P ty_m2 iv_m2_6 = true := by decide +kernel
theorem ok_iv_m2_7 : checkIv P ty_m2 iv_m2_7 = true := by decide +kernel
theorem ok_iv_m2_8 : checkIv P ty_m2 iv_m2_8 = true := by decide +kernel
theorem ok_iv_m2_9 : checkIv P ty_m2 iv_m2_9 = true := by decide +kernel
theorem ok_iv_m2_10 : checkIv P ty_m2 iv_m2_10 = true := by decide +kernel
theorem ok_iv_m2_11 : checkIv P ty_m2 iv_m2_11 = true := by decide +kernel
theorem ok_iv_m2_12 : checkIv P ty_m2 iv_m2_12 = true := by decide +kernel
theorem ok_iv_m2_13 : checkIv P ty_m2 iv_m2_13 = true := by decide +kernel
theorem ok_iv_m2_14 : checkIv P ty_m2 iv_m2_14 = true := by decide +kernel
theorem ok_iv_m2_15 : checkIv P ty_m2 iv_m2_15 = true := by decide +kernel
theorem ok_iv_m2_16 : checkIv P ty_m2 iv_m2_16 = true := by decide +kernel
theorem ok_iv_m2_17 : checkIv P ty_m2 iv_m2_17 = true := by decide +kernel
theorem all_m2 : checkAll P ty_m2 tl_m2 ivs_m2 = true := by
  unfold checkAll ivs_m2
  rw [tail_m2, show chain P.N tl_m2.e1 [iv_m2_0, iv_m2_1, iv_m2_2, iv_m2_3, iv_m2_4, iv_m2_5, iv_m2_6, iv_m2_7, iv_m2_8, iv_m2_9, iv_m2_10, iv_m2_11, iv_m2_12, iv_m2_13, iv_m2_14, iv_m2_15, iv_m2_16, iv_m2_17] = true from chain_m2]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, ok_iv_m2_0, ok_iv_m2_1, ok_iv_m2_2, ok_iv_m2_3, ok_iv_m2_4, ok_iv_m2_5, ok_iv_m2_6, ok_iv_m2_7, ok_iv_m2_8, ok_iv_m2_9, ok_iv_m2_10, ok_iv_m2_11, ok_iv_m2_12, ok_iv_m2_13, ok_iv_m2_14, ok_iv_m2_15, ok_iv_m2_16, ok_iv_m2_17]
theorem side_al : okQ .leaf (sideQ al) = true := by decide +kernel
theorem side_H : okQ .leaf (sideQ H) = true := by decide +kernel
theorem side_th : okQ .leaf (sideQ th) = true := by decide +kernel
theorem side_root : okQ .leaf (rootQ al g H) = true := by decide +kernel
theorem sides : SideS al g H th .leaf .leaf .leaf .leaf :=
  ⟨side_al, side_H, side_th, side_root⟩
/-- `θ ≤ 111/200` for `1 ≤ λ ≤ 9/5`. -/
theorem theta_bound {l : ℝ} (h0 : (1:ℝ)/1 ≤ l) (h1 : l ≤ (9:ℝ)/5) {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (hn : 0 < Fintype.card V) (A : Finset V) (hA : Heaviest G l A) :
    theta G l A ≤ (111:ℝ)/200 := by
  have ok : P.Ok := ⟨by decide, by decide, by decide⟩
  have h : InPiece P l := ⟨by refine le_trans (le_of_eq ?_) h0; norm_num [lam0, P],
    by refine le_trans h1 (le_of_eq ?_); norm_num [lam1, P]⟩
  have := theta_piece ok rfl sides all_m1 all_m2 h G hG hn A hA
  refine this.trans (le_of_eq ?_); norm_num [P]
end FPL.Disp.Joint.PS3
#print axioms FPL.Disp.Joint.PS3.theta_bound

import FPL.Sparse.Census.Sound
import FPL.Sparse.Census.LogConcave
import FPL.Sparse.Counts
import FPL.Sparse.IndepPoly
import FPL.HardCore.Basic
import FPL.Sparse.Basic

/-!
# 4.4: ranks 1 to 5, with the census

The census: every forest with at most 18 vertices is strictly log-concave up to rank 5 (`forest_le_18`).  In it: the rooted forests, the reduction of a forest graph to one
(the coefficient `j` of `I(G;x)` is `FPL.cnt G j`), and 4.4 without a hypothesis, strict at every rank
(`FPL.Sparse.rank_le_five_strict`).

S is claimed, not established.
-/

open Finset Polynomial
open scoped Classical

namespace FPL.Sparse.Census

open FPL.Sparse.LogConcave

/-- Digits in base `b`. -/
lemma digit_base {b : ℕ} (c : ℕ → ℕ) (hc : ∀ j, c j < b) (N : ℕ) : ∀ k,
    (∑ j ∈ range N, c j * b ^ j) / b ^ k % b = if k < N then c k else 0 := by
  induction N generalizing c with
  | zero => intro k; simp
  | succ N ih =>
    have hb : 0 < b := (Nat.zero_le _).trans_lt (hc 0)
    have e : ∑ j ∈ range (N + 1), c j * b ^ j = c 0 + b * ∑ j ∈ range N, c (j + 1) * b ^ j := by
      rw [sum_range_succ', mul_sum, add_comm]
      congr 1
      · simp
      · exact sum_congr rfl fun j _ => by ring
    intro k
    rw [e]
    cases k with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0)]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hc 0), zero_add,
        ih (fun j => c (j + 1)) (fun j => hc _) k]
      simp

/-- A rooted forest: `cons c r` is the forest `r` plus one tree, whose root has the forest `c` below it. -/
inductive RF where
  | nil : RF
  | cons (c r : RF) : RF

namespace RF

/-- Number of vertices. -/
def size : RF → ℕ
  | nil => 0
  | cons c r => c.size + 1 + r.size

mutual
/-- The independence polynomial of the forest. -/
noncomputable def P : RF → ℕ[X]
  | nil => 1
  | cons c r => P r * (P c + X * Q c)
/-- The independence polynomial of the forest without its roots. -/
noncomputable def Q : RF → ℕ[X]
  | nil => 1
  | cons c r => Q r * P c
end

/-- The independence polynomial of the tree with the forest `c` below the root. -/
noncomputable def I (c : RF) : ℕ[X] := P c + X * Q c

lemma P_cons (c r : RF) : P (cons c r) = P r * I c := by rw [P]; rfl
lemma Q_cons (c r : RF) : Q (cons c r) = Q r * P c := by rw [Q]

/-- The forests below the roots. -/
def comps : RF → List RF
  | nil => []
  | cons c r => c :: comps r

lemma P_eq (F : RF) : P F = (F.comps.map I).prod := by
  induction F with
  | nil => rfl
  | cons c r _ ih => rw [P_cons, comps, List.map_cons, List.prod_cons, ih, mul_comm]

lemma Q_eq (F : RF) : Q F = (F.comps.map P).prod := by
  induction F with
  | nil => rfl
  | cons c r _ ih => rw [Q_cons, comps, List.map_cons, List.prod_cons, ih, mul_comm]

lemma size_eq (F : RF) : F.size = (F.comps.map fun c => c.size + 1).sum := by
  induction F with
  | nil => rfl
  | cons c r _ ih => rw [size, comps, List.map_cons, List.sum_cons, ih]

/-- Every component can be taken out. -/
lemma take_out {F d : RF} (h : d ∈ F.comps) :
    ∃ r : RF, P F = I d * P r ∧ Q F = P d * Q r ∧ F.size = d.size + 1 + r.size ∧
      (∀ e ∈ r.comps, e ∈ F.comps) := by
  induction F with
  | nil => simp [comps] at h
  | cons c s _ ih =>
    rw [comps, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨s, by rw [P_cons, mul_comm], by rw [Q_cons, mul_comm], rfl,
        fun e he => List.mem_cons_of_mem _ he⟩
    · obtain ⟨r, h1, h2, h3, h4⟩ := ih h
      refine ⟨cons c r, ?_, ?_, ?_, ?_⟩
      · rw [P_cons, P_cons, h1]; ring
      · rw [Q_cons, Q_cons, h2]; ring
      · simp only [size, h3]; omega
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h4 e he)

lemma size_comp_lt {F d : RF} (h : d ∈ F.comps) : d.size < F.size := by
  obtain ⟨r, _, _, h3, _⟩ := take_out h
  omega

/-- **Rooting at a centroid.** Every tree has a root with all branches of at most half its size. -/
theorem centroid (c : RF) : ∃ c' : RF, c'.size = c.size ∧ I c' = I c ∧
    ∀ d ∈ c'.comps, 2 * (d.size + 1) ≤ c.size + 1 := by
  -- induction on the size of the branch that is too large
  have key : ∀ (m : ℕ) (c d : RF), d ∈ c.comps → d.size = m → c.size + 1 < 2 * (d.size + 1) →
      ∃ c' : RF, c'.size = c.size ∧ I c' = I c ∧ ∀ e ∈ c'.comps, 2 * (e.size + 1) ≤ c.size + 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro c d hd hm hbig
      obtain ⟨r, h1, h2, h3, _⟩ := take_out hd
      -- the new root is the root of the large branch
      set c1 : RF := cons r d with hc1
      have hsize : c1.size = c.size := by rw [hc1, size, h3]; omega
      have hI : I c1 = I c := by
        simp only [hc1, I, P_cons, Q_cons, h1, h2]; ring
      by_cases hgood : ∀ e ∈ c1.comps, 2 * (e.size + 1) ≤ c.size + 1
      · exact ⟨c1, hsize, hI, hgood⟩
      push Not at hgood
      obtain ⟨e, he, hbig'⟩ := hgood
      have he' : e ∈ d.comps := by
        rw [hc1, comps, List.mem_cons] at he
        rcases he with rfl | he
        · omega
        · exact he
      have hlt : e.size < m := hm ▸ size_comp_lt he'
      obtain ⟨c', a1, a2, a3⟩ := ih e.size hlt c1 e he rfl (by omega)
      exact ⟨c', a1.trans hsize, a2.trans hI, fun f hf => hsize ▸ a3 f hf⟩
  by_cases h : ∀ d ∈ c.comps, 2 * (d.size + 1) ≤ c.size + 1
  · exact ⟨c, rfl, rfl, h⟩
  · push Not at h
    obtain ⟨d, hd, hbig⟩ := h
    exact key d.size c d hd rfl hbig

/-! ## Coefficients: bounds and no internal zeros -/

/-- Coefficientwise order. -/
def Le (p q : ℕ[X]) : Prop := ∀ j, p.coeff j ≤ q.coeff j

lemma Le.mul {p q p' q' : ℕ[X]} (h : Le p p') (h' : Le q q') : Le (p * q) (p' * q') := fun j => by
  rw [coeff_mul, coeff_mul]
  exact sum_le_sum fun x _ => Nat.mul_le_mul (h _) (h' _)

lemma Le.add {p q p' q' : ℕ[X]} (h : Le p p') (h' : Le q q') : Le (p + q) (p' + q') := fun j => by
  rw [coeff_add, coeff_add]; exact Nat.add_le_add (h j) (h' j)

lemma Le.refl (p : ℕ[X]) : Le p p := fun _ => le_rfl

lemma Le.self_add (p q : ℕ[X]) : Le p (p + q) := fun j => by rw [coeff_add]; omega

lemma bounds (F : RF) : Le (P F) ((1 + X) ^ F.size) ∧ Le (Q F) ((1 + X) ^ F.size) ∧ Le (Q F) (P F) := by
  induction F with
  | nil => exact ⟨Le.refl _, Le.refl _, Le.refl _⟩
  | cons c r ihc ihr =>
    obtain ⟨c1, c2, _⟩ := ihc
    obtain ⟨r1, r2, r3⟩ := ihr
    have e : ((1 : ℕ[X]) + X) ^ (cons c r).size =
        (1 + X) ^ r.size * ((1 + X) ^ c.size + X * (1 + X) ^ c.size) := by
      rw [size, show c.size + 1 + r.size = r.size + (c.size + 1) by ring, pow_add, pow_succ]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [P_cons, e]
      exact r1.mul (c1.add ((Le.refl X).mul c2))
    · rw [Q_cons, e]
      exact r2.mul (fun j => (c1 j).trans (Le.self_add _ _ j))
    · rw [P_cons, Q_cons]
      exact r3.mul (Le.self_add _ _)

lemma coeff_P_le (F : RF) (j : ℕ) : (P F).coeff j ≤ F.size.choose j := by
  have := (bounds F).1 j
  rwa [coeff_one_add_X_pow] at this

lemma coeff_P_lt {F : RF} (h : F.size ≤ 18) (j : ℕ) : (P F).coeff j < 65536 := by
  have h1 := coeff_P_le F j
  have h2 : F.size.choose j ≤ (18 : ℕ).choose j := Nat.choose_le_choose j h
  have h3 : (18 : ℕ).choose j ≤ (18 : ℕ).choose (18 / 2) := Nat.choose_le_middle j 18
  have h4 : (18 : ℕ).choose (18 / 2) = 48620 := by decide
  omega

lemma downClosed_I {c : RF} (hP : DownClosed (P c)) : DownClosed (I c) := by
  intro j h
  have hQ := (bounds c).2.2
  rw [I, coeff_add, coeff_X_mul] at h
  have : (P c).coeff j ≠ 0 := by
    rcases Nat.eq_zero_or_pos ((P c).coeff (j + 1)) with h0 | h0
    · rw [h0, zero_add] at h
      have := hQ j
      omega
    · exact hP j (by omega)
  rw [I, coeff_add]
  omega

lemma downClosed_P (F : RF) : DownClosed (P F) := by
  induction F with
  | nil => exact DownClosed.one
  | cons c r ihc ihr => rw [P_cons]; exact ihr.mul (downClosed_I ihc)

/-! ## Records -/

/-- `p(2^16) mod 2^112`. -/
noncomputable def ev (p : ℕ[X]) : ℕ := p.eval 65536 % M

lemma prodp_ev {α : Type} (f : α → ℕ[X]) (g : α → Item) (l : List α)
    (hg : ∀ a ∈ l, (g a).p = ev (f a)) : prodp 1 (l.map g) = ev (l.map f).prod := by
  unfold prodp ev
  rw [one_mul, eval_list_prod, List.map_map, List.map_map, List.prod_nat_mod, List.map_map]
  conv_rhs => rw [List.prod_nat_mod, List.map_map]
  congr 2
  refine List.map_congr_left fun a ha => ?_
  simp [hg a ha, ev]

lemma prodq_ev {α : Type} (f : α → ℕ[X]) (g : α → Item) (l : List α)
    (hg : ∀ a ∈ l, (g a).q = ev (f a)) : prodq 1 (l.map g) = ev (l.map f).prod := by
  unfold prodq ev
  rw [one_mul, eval_list_prod, List.map_map, List.map_map, List.prod_nat_mod, List.map_map]
  conv_rhs => rw [List.prod_nat_mod, List.map_map]
  congr 2
  refine List.map_congr_left fun a ha => ?_
  simp [hg a ha, ev]

lemma join_ev (c : RF) : join (ev (P c)) (ev (Q c)) = ev (I c) := by
  change (ev (P c) + (ev (Q c)) <<< 16) % M = (I c).eval 65536 % M
  rw [Nat.shiftLeft_eq, I, eval_add, eval_mul, eval_X]
  unfold ev
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mul_mod, ← Nat.add_mod]
  congr 1
  ring

/-- The item of the tree with the forest `c` below the root. -/
noncomputable def item (c : RF) : Item := ⟨c.size + 1, ev (I c), ev (P c)⟩

/-- The items of the components give the records of the forest. -/
lemma records (F : RF) (h : ∀ d ∈ F.comps, item d ∈ items) :
    ∃ l : List Item, (∀ x ∈ l, x ∈ items) ∧ sizes l = F.size ∧ prodp 1 l = ev (P F) ∧ prodq 1 l = ev (Q F) := by
  refine ⟨F.comps.map item, fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    exact h d hd
  · rw [sizes, List.map_map, size_eq]; rfl
  · rw [P_eq]; exact prodp_ev I item _ fun _ _ => rfl
  · rw [Q_eq]; exact prodq_ev P item _ fun _ _ => rfl

/-- Every rooted tree with at most 9 vertices is in the table. -/
theorem item_mem (c : RF) (h : c.size ≤ 8) : item c ∈ items := by
  induction hn : c.size using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    have hc : ∀ d ∈ c.comps, item d ∈ items := fun d hd => by
      have := size_comp_lt hd
      exact ih d.size (by omega) d (by omega) rfl
    obtain ⟨l, h1, h2, h3, h4⟩ := records c hc
    have := closed_mem l h1 (by omega)
    rw [h2, h3, h4, join_ev] at this
    exact this

/-- A tree with at most 18 vertices passes the check. -/
theorem lc5_tree (c : RF) (h : c.size ≤ 17) : lc5 (ev (I c)) = true := by
  obtain ⟨c', h1, h2, h3⟩ := centroid c
  have hc : ∀ d ∈ c'.comps, item d ∈ items := fun d hd =>
    item_mem d (by have := h3 d hd; omega)
  obtain ⟨l, a1, a2, a3, a4⟩ := records c' hc
  have := census_lc5 l a1 (by omega)
  rwa [a3, a4, join_ev, h2] at this

/-- The base `2^16` digits of the record are the coefficients. -/
lemma digit_ev (p : ℕ[X]) (hp : ∀ j, p.coeff j < 65536) {k : ℕ} (hk : k ≤ 6) :
    Nat.land (Nat.shiftRight (ev p) (16 * k)) 65535 = p.coeff k := by
  change (ev p >>> (16 * k)) &&& (2 ^ 16 - 1) = p.coeff k
  rw [Nat.and_two_pow_sub_one_eq_mod, show (2 : ℕ) ^ 16 = 65536 by norm_num]
  have e1 : (2 : ℕ) ^ (16 * k) = 65536 ^ k := by rw [pow_mul]; norm_num
  have e2 : M = 65536 ^ k * (65536 * 65536 ^ (6 - k)) := by
    rw [← pow_succ', ← pow_add, show k + (6 - k + 1) = 7 by omega]; norm_num [M]
  unfold ev
  rw [Nat.shiftRight_eq_div_pow, e1, e2, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod,
    eval_eq_sum_range, digit_base _ hp]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma lc_of_check (p : ℕ[X]) (hp : ∀ j, p.coeff j < 65536) (h : lc5 (ev p) = true) : LC 5 p := by
  have d0 := digit_ev p hp (k := 0) (by omega)
  have d1 := digit_ev p hp (k := 1) (by omega)
  have d2 := digit_ev p hp (k := 2) (by omega)
  have d3 := digit_ev p hp (k := 3) (by omega)
  have d4 := digit_ev p hp (k := 4) (by omega)
  have d5 := digit_ev p hp (k := 5) (by omega)
  have d6 := digit_ev p hp (k := 6) (by omega)
  have d0' : Nat.land (ev p) 65535 = p.coeff 0 := by simpa using d0
  norm_num only at d1 d2 d3 d4 d5 d6
  unfold lc5 at h
  simp only [force_eq, d0', d1, d2, d3, d4, d5, d6] at h
  have get : ∀ a b c : ℕ, Nat.ble (Nat.mul a c) (Nat.pred (Nat.mul b b)) = true → b ≠ 0 → a * c < b ^ 2 := by
    intro a b c h hb
    have h1 : a * c ≤ b * b - 1 := by simpa using h
    have h2 : 0 < b * b := Nat.mul_pos (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hb)
    rw [sq]; omega
  have cc : ∀ x y : Bool, cond x y false = true → x = true ∧ y = true := by decide
  obtain ⟨h1, h⟩ := cc _ _ h
  obtain ⟨h2, h⟩ := cc _ _ h
  obtain ⟨h3, h⟩ := cc _ _ h
  obtain ⟨h4, h⟩ := cc _ _ h
  intro k hk hk' h0
  interval_cases k
  · exact get _ _ _ h1 h0
  · exact get _ _ _ h2 h0
  · exact get _ _ _ h3 h0
  · exact get _ _ _ h4 h0
  · exact get _ _ _ h h0

/-- **Every rooted forest with at most 18 vertices is strictly log-concave at the ranks 1 to 5** (where `i_k > 0`). -/
theorem lc_forest (F : RF) (h : F.size ≤ 18) : LC 5 (P F) := by
  induction F with
  | nil => exact LC.one 5
  | cons c r _ ih =>
    simp only [size] at h
    rw [P_cons]
    refine LC.mul (downClosed_P r) (downClosed_I (downClosed_P c)) (ih (by omega)) ?_
    have hlt : ∀ j, (I c).coeff j < 65536 := by
      have e : I c = P (cons c nil) := by rw [P_cons, P, one_mul]
      intro j
      rw [e]
      exact coeff_P_lt (by simp only [size]; omega) j
    exact lc_of_check _ hlt (lc5_tree c (by omega))

end RF

/-! ## Forests as graphs -/

/-- Two forests side by side. -/
def RF.app : RF → RF → RF
  | RF.nil, G => G
  | RF.cons c r, G => RF.cons c (RF.app r G)

lemma RF.app_spec (F H : RF) : RF.P (F.app H) = RF.P F * RF.P H ∧ RF.Q (F.app H) = RF.Q F * RF.Q H ∧
    (F.app H).size = F.size + H.size := by
  induction F with
  | nil => simp [RF.app, RF.P, RF.Q, RF.size]
  | cons c r _ ih =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [RF.app, RF.P_cons, ih.1]; ring
    · simp only [RF.app, RF.Q_cons, ih.2.1]; ring
    · simp only [RF.app, RF.size, ih.2.2]; omega

section Rooted
open FPL
variable {V : Type} [Fintype V] (G : SimpleGraph V) (R : Rooting G)

/-- `U` contains the children of its vertices. -/
def Closed (U : Finset V) : Prop := ∀ v c, v ∈ U → R.par c = some v → c ∈ U

/-- The vertices of `U` whose parent is not in `U`. -/
noncomputable def tops (U : Finset V) : Finset V := U.filter fun v => ∀ p, R.par v = some p → p ∉ U

/-- A closed vertex set is a rooted forest. -/
lemma exists_RF_closed (U : Finset V) (hU : Closed G R U) :
    ∃ F : RF, F.size = U.card ∧ RF.P F = ipoly G U ∧ RF.Q F = ipoly G (U \ tops G R U) := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · refine ⟨RF.nil, by simp [RF.size, ← hn], ?_, ?_⟩
      · rw [RF.P, ipoly_empty]
      · rw [RF.Q, empty_sdiff, ipoly_empty]
    obtain ⟨v, hv, hmin⟩ := U.exists_min_image R.rk hne
    -- `v` is a top
    have hvtop : ∀ p, R.par v = some p → p ∉ U := fun p hp hpU =>
      absurd (hmin p hpU) (not_le.2 (R.rk_lt p v hp))
    set D := U.filter fun u => u ∈ R.below v with hD
    have vD : v ∈ D := mem_filter.2 ⟨hv, HardCore.Core.self_mem_below R v⟩
    -- `D` and `U \ D` are closed
    have closedD : Closed G R D := by
      intro u c hu hc
      obtain ⟨huU, hub⟩ := mem_filter.1 hu
      exact mem_filter.2 ⟨hU u c huU hc, HardCore.Core.below_of_par R hc hub⟩
    have key : ∀ u c, u ∈ U → R.par c = some u → c ∈ D → u ∈ D := by
      intro u c huU hc hcD
      obtain ⟨-, hcb⟩ := mem_filter.1 hcD
      refine mem_filter.2 ⟨huU, ?_⟩
      have hcv : c ≠ v := fun e => hvtop u (e ▸ hc) huU
      rw [HardCore.Core.mem_below] at hcb ⊢
      rcases Relation.ReflTransGen.cases_head hcb with e | ⟨w, hw, hwv⟩
      · exact absurd e hcv
      · have hw' : R.par c = some w := hw
        rw [hc, Option.some.injEq] at hw'
        exact hw' ▸ hwv
    have closedE : Closed G R (U \ D) := by
      intro u c hu hc
      obtain ⟨huU, huD⟩ := mem_sdiff.1 hu
      exact mem_sdiff.2 ⟨hU u c huU hc, fun hcD => huD (key u c huU hc hcD)⟩
    have DU : D ⊆ U := filter_subset _ _
    by_cases hDU : D = U
    · -- one tree: take away its root
      set U' := U.erase v with hU'
      have closed' : Closed G R U' := by
        intro u c hu hc
        obtain ⟨hne', huU⟩ := mem_erase.1 hu
        refine mem_erase.2 ⟨fun e => hvtop u (e ▸ hc) huU, hU u c huU hc⟩
      have hcard : U'.card + 1 = U.card := by rw [hU']; exact card_erase_add_one hv
      obtain ⟨F, f1, f2, f3⟩ := ih U'.card (by omega) U' closed' rfl
      -- the tops of `U'` are the children of `v`
      have htops : U' \ tops G R U' = U.filter fun u => u ≠ v ∧ ¬ G.Adj v u := by
        ext u
        simp only [tops, mem_sdiff, mem_filter, hU', mem_erase, not_and, not_forall, not_not]
        constructor
        · rintro ⟨⟨hne', huU⟩, h⟩
          obtain ⟨p, hp, hpv, hpU⟩ : ∃ p, R.par u = some p ∧ p ≠ v ∧ p ∈ U := by
            have h' := h ⟨hne', huU⟩
            obtain ⟨p, hp, hp'⟩ := h'
            exact ⟨p, hp, hp'.1, hp'.2⟩
          refine ⟨huU, hne', fun hadj => ?_⟩
          rcases (R.adj_iff v u).1 hadj with h1 | h1
          · exact hvtop u h1 huU
          · rw [hp, Option.some.injEq] at h1; exact hpv h1
        · rintro ⟨huU, hne', hnadj⟩
          refine ⟨⟨hne', huU⟩, fun _ => ?_⟩
          have huD : u ∈ D := by rw [hDU]; exact huU
          have hub := (HardCore.Core.mem_below R).1 (mem_filter.1 huD).2
          rcases Relation.ReflTransGen.cases_head hub with e | ⟨p, hp, hpv⟩
          · exact absurd e hne'
          have hp' : R.par u = some p := hp
          refine ⟨p, hp', fun e => hnadj ((R.adj_iff v u).2 (Or.inr (e ▸ hp'))), ?_⟩
          -- `p` lies below `v`, hence in `U`
          have up : ∀ a b : V, R.par a = some b → a ∈ U → b ≠ v → Relation.ReflTransGen
              (fun a b => R.par a = some b) b v → b ∈ U := by
            intro a b hab _ _ hbv
            have hsub : ∀ w, Relation.ReflTransGen (fun a b => R.par a = some b) w v → w ∈ U := by
              intro w hw
              have : w ∈ R.below v := (HardCore.Core.mem_below R).2 hw
              induction hw using Relation.ReflTransGen.head_induction_on with
              | refl => exact hv
              | head h1 h2 ih2 =>
                have h2' := (HardCore.Core.mem_below R).2 h2
                exact hU _ _ (ih2 h2') h1
            exact hsub b hbv
          exact up u p hp' huU (fun e => hnadj ((R.adj_iff v u).2 (Or.inr (e ▸ hp')))) hpv
      have htopsU : tops G R U = {v} := by
        ext u
        simp only [tops, mem_filter, mem_singleton]
        constructor
        · rintro ⟨huU, h⟩
          by_contra hne'
          have huD : u ∈ D := by rw [hDU]; exact huU
          have hub := (HardCore.Core.mem_below R).1 (mem_filter.1 huD).2
          rcases Relation.ReflTransGen.cases_head hub with e | ⟨p, hp, hpv⟩
          · exact hne' e
          have hpU : p ∈ U := by
            have : ∀ w, Relation.ReflTransGen (fun a b => R.par a = some b) w v → w ∈ U := by
              intro w hw
              induction hw using Relation.ReflTransGen.head_induction_on with
              | refl => exact hv
              | head h1 _ ih2 => exact hU _ _ ih2 h1
            exact this p hpv
          exact h p hp hpU
        · rintro rfl
          exact ⟨hv, hvtop⟩
      refine ⟨RF.cons F RF.nil, ?_, ?_, ?_⟩
      · simp only [RF.size, f1]; omega
      · rw [RF.P_cons, RF.P, one_mul, RF.I, f2, f3, htops, hU']
        exact (ipoly_vertex G hv).symm
      · rw [RF.Q_cons, RF.Q, one_mul, f2, htopsU, sdiff_singleton_eq_erase]
    · -- two smaller closed sets
      set E := U \ D with hE
      have hUE : D ∪ E = U := union_sdiff_of_subset DU
      have hdis : Disjoint D E := disjoint_sdiff
      have hcard : D.card + E.card = U.card := by rw [← card_union_of_disjoint hdis, hUE]
      have hEpos : 0 < E.card := by
        rw [card_pos, hE, sdiff_nonempty]
        exact fun h => hDU (Subset.antisymm DU h)
      have hDpos : 0 < D.card := card_pos.2 ⟨v, vD⟩
      have noedge : ∀ a ∈ D, ∀ b ∈ E, ¬ G.Adj a b := by
        intro a ha b hb hab
        obtain ⟨hbU, hbD⟩ := mem_sdiff.1 hb
        rcases (R.adj_iff a b).1 hab with h | h
        · exact hbD (key b a hbU h ha)
        · exact hbD (closedD a b ha h)
      obtain ⟨F1, a1, a2, a3⟩ := ih D.card (by omega) D closedD rfl
      obtain ⟨F2, b1, b2, b3⟩ := ih E.card (by omega) E closedE rfl
      have htops : tops G R U = tops G R D ∪ tops G R E := by
        ext u
        simp only [tops, mem_union, mem_filter]
        constructor
        · rintro ⟨huU, h⟩
          rcases mem_union.1 (hUE.symm ▸ huU) with hu | hu
          · exact Or.inl ⟨hu, fun p hp hpD => h p hp (DU hpD)⟩
          · exact Or.inr ⟨hu, fun p hp hpE => h p hp (mem_sdiff.1 hpE).1⟩
        · rintro (⟨hu, h⟩ | ⟨hu, h⟩)
          · exact ⟨DU hu, fun p hp hpU => h p hp (key p u hpU hp hu)⟩
          · obtain ⟨huU, huD⟩ := mem_sdiff.1 hu
            exact ⟨huU, fun p hp hpU => h p hp (mem_sdiff.2 ⟨hpU, fun hpD => huD (closedD p u hpD hp)⟩)⟩
      have hsd : U \ tops G R U = (D \ tops G R D) ∪ (E \ tops G R E) := by
        rw [htops]
        ext u
        have tD : u ∈ tops G R D → u ∈ D := fun h => (mem_filter.1 h).1
        have tE : u ∈ tops G R E → u ∈ E := fun h => (mem_filter.1 h).1
        have dj : u ∈ D → u ∉ E := fun h => (disjoint_left.1 hdis) h
        have mu : u ∈ U ↔ u ∈ D ∨ u ∈ E := by rw [← mem_union, hUE]
        simp only [mem_sdiff, mem_union, not_or, mu]
        tauto
      refine ⟨F1.app F2, ?_, ?_, ?_⟩
      · rw [(RF.app_spec F1 F2).2.2, a1, b1, hcard, hn]
      · rw [(RF.app_spec F1 F2).1, a2, b2, ← ipoly_union G hdis noedge, hUE]
      · rw [(RF.app_spec F1 F2).2.1, a3, b3, hsd,
          ipoly_union G (hdis.mono sdiff_subset sdiff_subset)
            (fun a ha b hb => noedge a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1)]

/-- **A forest graph is a rooted forest** with the same counts. -/
theorem exists_RF (hG : G.IsAcyclic) :
    ∃ F : RF, F.size = Fintype.card V ∧ ∀ j, (RF.P F).coeff j = cnt G j := by
  have hex : ∀ c : G.ConnectedComponent, ∃ v, G.connectedComponentMk v = c := fun c => by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => exact ⟨v, rfl⟩
  choose o ho using hex
  obtain ⟨R, -⟩ := FPL.HardCore.s2_rooting G hG o ho
  obtain ⟨F, f1, f2, -⟩ := exists_RF_closed G R univ (fun _ c _ _ => mem_univ c)
  exact ⟨F, f1.trans card_univ, fun j => by rw [f2, coeff_ipoly_univ]⟩

end Rooted

/-- **Every forest with at most 18 vertices is strictly log-concave at the ranks 1 to 5** (where `i_k > 0`); the cutoff
plays no role. -/
theorem forest_le_18 {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) (hV : Fintype.card V ≤ 18)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 5) (h0 : FPL.cnt G k ≠ 0) :
    FPL.cnt G (k - 1) * FPL.cnt G (k + 1) < FPL.cnt G k ^ 2 := by
  obtain ⟨F, hF, h⟩ := exists_RF G hG
  have := RF.lc_forest F (by omega) k hk hk' (by rwa [h])
  rwa [h, h, h] at this

end FPL.Sparse.Census

/-! ## 4.4 -/

/-- **[4.4], strict.** For `1 ≤ k ≤ 5` below the cutoff of a forest, `i_{k-1} i_{k+1} < i_k²`.  Rank 1: `i_2 ≤ C(n,2) < n²`.
Rank 2: the counts of `i_2`, `i_3` and at most `n - 1` edges.  Ranks 3 to 5: 4.2(a), which is strict, or the census. -/
theorem FPL.Sparse.rank_le_five_strict {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) (k : ℕ)
    (hk : 1 ≤ k) (hk' : k ≤ 5) (h : k < FPL.cutoff G) :
    FPL.cnt G (k - 1) * FPL.cnt G (k + 1) < FPL.cnt G k ^ 2 := by
  have hpos := (s1_1 G k hk h).2.2.2.2.1
  by_cases hn : Fintype.card V ≤ 18
  · exact Sparse.Census.forest_le_18 G hG hn k hk hk' hpos.ne'
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · interval_cases k
    · rw [Nat.sub_self, cnt_zero, one_mul, cnt_one]
      refine (cnt_le_choose G 2).trans_lt ?_
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_le_self _ _).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    · show FPL.cnt G 1 * FPL.cnt G 3 < _
      rw [cnt_one]
      have h3 := cnt_three_le G
      have h2 := cnt_two G
      have h1 := forest_edges G hG (by omega)
      obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 19 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
      rw [hm] at h1 h2 h3 ⊢
      have hc : (m + 19).choose 2 * 2 = (m + 19) * (m + 18) := by
        rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 19)).two_dvd
      have h4 : (m + 19) * (m + 17) < 3 * FPL.cnt G 2 := by nlinarith
      rw [show m + 19 - 3 + 1 = m + 17 by omega] at h3
      have : 3 * ((m + 19) * FPL.cnt G 3) < 3 * FPL.cnt G 2 ^ 2 := by
        calc 3 * ((m + 19) * FPL.cnt G 3) = (m + 19) * (FPL.cnt G 3 * 3) := by ring
          _ ≤ (m + 19) * (FPL.cnt G 2 * (m + 17)) := Nat.mul_le_mul_left _ h3
          _ = FPL.cnt G 2 * ((m + 19) * (m + 17)) := by ring
          _ < FPL.cnt G 2 * (3 * FPL.cnt G 2) := Nat.mul_lt_mul_of_pos_left h4 hpos
          _ = _ := by ring
      omega
  · refine s4_2a G hG k h3 ?_ hpos
    obtain ⟨a3, a4, a5, -⟩ := C2
    interval_cases k <;> omega

#print axioms FPL.Sparse.rank_le_five_strict
#print axioms FPL.Sparse.Census.forest_le_18
#print axioms FPL.Sparse.Census.exists_RF

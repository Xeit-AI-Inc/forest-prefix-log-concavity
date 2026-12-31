import FPL.Size.RayGrid
import FPL.Size.RayGrid1
import FPL.Size.RayGrid2

namespace FPL.Size.Ray

set_option maxHeartbeats 3000000 in
theorem cover (j : Bool) {h l : ℝ} (h0 : 0 ≤ h) (h1 : h < 1)
    (l0 : 163 / 100 ≤ l) (l1 : l < 271 / 100) :
    ∃ a b c d : ℕ, ↑a ≤ 1000*h ∧ 1000*h < ↑b ∧ ↑c ≤ 100*l ∧ 100*l < ↑d ∧
      ∀ u : Bool, check (rect j u a b c d) = true := by
  cases j
  · rcases lt_or_ge (1000*h) 180 with e0 | e0
    · exact ⟨0, 180, 163, 271, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell0⟩
    · rcases lt_or_ge (1000*h) 380 with e1 | e1
      · exact ⟨180, 380, 163, 271, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell1⟩
      · rcases lt_or_ge (1000*h) 850 with e2 | e2
        · exact ⟨380, 850, 163, 271, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell2⟩
        · exact ⟨850, 1000, 163, 271, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell3⟩
  · rcases lt_or_ge (1000*h) 173 with e0 | e0
    · exact ⟨0, 173, 163, 271, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell4⟩
    · rcases lt_or_ge (1000*h) 206 with e1 | e1
      · rcases lt_or_ge (100*l) 236 with f0 | f0
        · exact ⟨173, 206, 163, 236, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell5⟩
        · rcases lt_or_ge (100*l) 247 with f1 | f1
          · exact ⟨173, 206, 236, 247, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell6⟩
          · exact ⟨173, 206, 247, 271, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell7⟩
      · rcases lt_or_ge (1000*h) 217 with e2 | e2
        · rcases lt_or_ge (100*l) 230 with f0 | f0
          · exact ⟨206, 217, 163, 230, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell8⟩
          · rcases lt_or_ge (100*l) 237 with f1 | f1
            · exact ⟨206, 217, 230, 237, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell9⟩
            · rcases lt_or_ge (100*l) 246 with f2 | f2
              · exact ⟨206, 217, 237, 246, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell10⟩
              · exact ⟨206, 217, 246, 271, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell11⟩
        · rcases lt_or_ge (1000*h) 238 with e3 | e3
          · rcases lt_or_ge (100*l) 226 with f0 | f0
            · exact ⟨217, 238, 163, 226, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell12⟩
            · rcases lt_or_ge (100*l) 236 with f1 | f1
              · exact ⟨217, 238, 226, 236, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell13⟩
              · exact ⟨217, 238, 236, 271, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell14⟩
          · rcases lt_or_ge (1000*h) 304 with e4 | e4
            · rcases lt_or_ge (100*l) 223 with f0 | f0
              · exact ⟨238, 304, 163, 223, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell15⟩
              · exact ⟨238, 304, 223, 271, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell16⟩
            · rcases lt_or_ge (1000*h) 347 with e5 | e5
              · rcases lt_or_ge (100*l) 219 with f0 | f0
                · exact ⟨304, 347, 163, 219, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell17⟩
                · exact ⟨304, 347, 219, 271, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell18⟩
              · rcases lt_or_ge (1000*h) 472 with e6 | e6
                · rcases lt_or_ge (100*l) 204 with f0 | f0
                  · exact ⟨347, 472, 163, 204, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell19⟩
                  · exact ⟨347, 472, 204, 271, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell20⟩
                · exact ⟨472, 1000, 163, 271, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, cell21⟩

end FPL.Size.Ray

import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 6

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 14 search nodes. -/
theorem piece5 : loopN (df chkTree 10) 9 8 1030009635029527513285186289665 65537 14 (items.drop 468) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece20 : loopN (df chkTree 12) 11 6 2418017664429581492682753 65537 318 (items.drop 6) = true := by
  decide +kernel

/-- 37 search nodes. -/
theorem piece25 : loopN (df chkTree 12) 10 7 79236625345497095829247688705 4295098369 37 (items.drop 445) = true := by
  decide +kernel

/-- 5 search nodes. -/
theorem piece35 : loopN (df chkTree 13) 13 4 18447869999386460161 1 5 (items.drop 477) = true := by
  decide +kernel

/-- 650 search nodes. -/
theorem piece49 : loopN (df chkTree 14) 14 3 281487861809153 1 1 (items.drop 4) = true := by
  decide +kernel

/-- 534 search nodes. -/
theorem piece63 : loopN (df chkTree 14) 14 3 281487861809153 1 3 (items.drop 21) = true := by
  decide +kernel

/-- 5 search nodes. -/
theorem piece88 : loopN (df chkTree 14) 13 4 562971428519937 65537 5 (items.drop 477) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece102 : loopN (df chkTree 14) 11 6 55343047022435762177 8590131201 238 (items.drop 5) = true := by
  decide +kernel

/-- 462 search nodes. -/
theorem piece121 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 21) = true := by
  decide +kernel

/-- 610 search nodes. -/
theorem piece136 : loopN (df chkTree 15) 15 2 4295098369 1 2 (items.drop 36) = true := by
  decide +kernel

/-- 600 search nodes. -/
theorem piece150 : loopN (df chkTree 14) 12 5 1125934266908673 4295098369 1 (items.drop 2) = true := by
  decide +kernel

/-- 551 search nodes. -/
theorem piece164 : loopN (df chkTree 15) 14 3 8590131201 65537 1 (items.drop 7) = true := by
  decide +kernel

/-- 474 search nodes. -/
theorem piece166 : loopN (df chkTree 15) 14 3 8590131201 65537 1 (items.drop 9) = true := by
  decide +kernel

/-- 698 search nodes. -/
theorem piece176 : loopN (df chkTree 15) 14 3 8590131201 65537 4 (items.drop 24) = true := by
  decide +kernel

/-- 570 search nodes. -/
theorem piece190 : loopN (df chkTree 15) 13 4 281492156841985 131073 3 (items.drop 9) = true := by
  decide +kernel

/-- 5 search nodes. -/
theorem piece207 : loopN (df chkTree 15) 13 4 281492156841985 4295098369 5 (items.drop 477) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece221 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 8) = true := by
  decide +kernel

/-- 466 search nodes. -/
theorem piece230 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 17) = true := by
  decide +kernel

/-- 451 search nodes. -/
theorem piece245 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 32) = true := by
  decide +kernel

/-- 409 search nodes. -/
theorem piece287 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 74) = true := by
  decide +kernel

/-- 627 search nodes. -/
theorem piece299 : loopN (df chkTree 16) 16 1 65537 1 6 (items.drop 93) = true := by
  decide +kernel

/-- 158 search nodes. -/
theorem piece313 : loopN (df chkTree 14) 11 6 2251851353686017 281487861809153 158 (items.drop 324) = true := by
  decide +kernel

/-- 510 search nodes. -/
theorem piece348 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 9) = true := by
  decide +kernel

/-- 475 search nodes. -/
theorem piece353 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 14) = true := by
  decide +kernel

/-- 666 search nodes. -/
theorem piece409 : loopN (df chkTree 16) 14 3 4295163905 131073 4 (items.drop 32) = true := by
  decide +kernel

/-- 683 search nodes. -/
theorem piece413 : loopN (df chkTree 15) 11 6 18448432970814849025 18447869999386460161 10 (items.drop 3) = true := by
  decide +kernel

/-- 471 search nodes. -/
theorem piece423 : loopN (df chkTree 16) 14 3 4295163905 4295098369 1 (items.drop 12) = true := by
  decide +kernel

/-- 650 search nodes. -/
theorem piece427 : loopN (df chkTree 16) 14 3 4295163905 4295098369 2 (items.drop 16) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece434 : loopN (df chkTree 16) 14 3 4295163905 4295098369 35 (items.drop 49) = true := by
  decide +kernel

/-- 570 search nodes. -/
theorem piece464 : loopN (df chkTree 16) 13 4 281487861874689 281487861809153 3 (items.drop 9) = true := by
  decide +kernel

/-- 459 search nodes. -/
theorem piece495 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 24) = true := by
  decide +kernel

/-- 451 search nodes. -/
theorem piece503 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 32) = true := by
  decide +kernel

/-- 439 search nodes. -/
theorem piece515 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 44) = true := by
  decide +kernel

/-- 438 search nodes. -/
theorem piece516 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 45) = true := by
  decide +kernel

/-- 423 search nodes. -/
theorem piece531 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 60) = true := by
  decide +kernel

/-- 422 search nodes. -/
theorem piece532 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 61) = true := by
  decide +kernel

/-- 409 search nodes. -/
theorem piece545 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 74) = true := by
  decide +kernel

/-- 391 search nodes. -/
theorem piece563 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 92) = true := by
  decide +kernel

/-- 390 search nodes. -/
theorem piece564 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 93) = true := by
  decide +kernel

/-- 359 search nodes. -/
theorem piece595 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 124) = true := by
  decide +kernel

/-- 358 search nodes. -/
theorem piece596 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 125) = true := by
  decide +kernel

/-- 671 search nodes. -/
theorem piece611 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 147) = true := by
  decide +kernel

/-- 627 search nodes. -/
theorem piece622 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 169) = true := by
  decide +kernel

end FPL.Sparse.Census

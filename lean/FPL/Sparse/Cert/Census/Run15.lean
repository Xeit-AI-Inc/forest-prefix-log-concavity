import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 15

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 417 search nodes. -/
theorem piece3 : loopN (df chkTree 10) 10 7 554622525687708164661690433537 1 417 (items.drop 65) = true := by
  decide +kernel

/-- 621 search nodes. -/
theorem piece6 : loopN (df chkTree 11) 11 6 79235416345888816038194577409 1 4 (items.drop 2) = true := by
  decide +kernel

/-- 468 search nodes. -/
theorem piece60 : loopN (df chkTree 14) 14 3 281487861809153 1 1 (items.drop 15) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece73 : loopN (df chkTree 13) 11 6 73790354050393702401 4295098369 318 (items.drop 6) = true := by
  decide +kernel

/-- 678 search nodes. -/
theorem piece82 : loopN (df chkTree 14) 13 4 562971428519937 65537 2 (items.drop 7) = true := by
  decide +kernel

/-- 639 search nodes. -/
theorem piece85 : loopN (df chkTree 14) 13 4 562971428519937 65537 6 (items.drop 15) = true := by
  decide +kernel

/-- 321 search nodes. -/
theorem piece101 : loopN (df chkTree 14) 11 6 55343047022435762177 4295163905 321 (items.drop 161) = true := by
  decide +kernel

/-- 78 search nodes. -/
theorem piece107 : loopN (df chkTree 14) 11 6 1209018056431274006282241 281487861809153 78 (items.drop 404) = true := by
  decide +kernel

/-- 501 search nodes. -/
theorem piece110 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 10) = true := by
  decide +kernel

/-- 642 search nodes. -/
theorem piece137 : loopN (df chkTree 15) 15 2 4295098369 1 4 (items.drop 38) = true := by
  decide +kernel

/-- 583 search nodes. -/
theorem piece163 : loopN (df chkTree 15) 14 3 8590131201 65537 1 (items.drop 6) = true := by
  decide +kernel

/-- 534 search nodes. -/
theorem piece175 : loopN (df chkTree 15) 14 3 8590131201 65537 3 (items.drop 21) = true := by
  decide +kernel

/-- 666 search nodes. -/
theorem piece178 : loopN (df chkTree 15) 14 3 8590131201 65537 4 (items.drop 32) = true := by
  decide +kernel

/-- 686 search nodes. -/
theorem piece179 : loopN (df chkTree 15) 14 3 8590131201 65537 13 (items.drop 36) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece184 : loopN (df chkTree 14) 10 7 1209054951608292760551425 562971428519937 442 (items.drop 3) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece191 : loopN (df chkTree 15) 13 4 281492156841985 131073 3 (items.drop 12) = true := by
  decide +kernel

/-- 188 search nodes. -/
theorem piece211 : loopN (df chkTree 15) 12 5 844454995230721 4295163905 188 (items.drop 294) = true := by
  decide +kernel

/-- 464 search nodes. -/
theorem piece232 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 19) = true := by
  decide +kernel

/-- 444 search nodes. -/
theorem piece252 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 39) = true := by
  decide +kernel

/-- 433 search nodes. -/
theorem piece263 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 50) = true := by
  decide +kernel

/-- 428 search nodes. -/
theorem piece268 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 55) = true := by
  decide +kernel

/-- 416 search nodes. -/
theorem piece280 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 67) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece339 : loopN (df chkTree 15) 11 6 1688897105297409 281492156841985 157 (items.drop 4) = true := by
  decide +kernel

/-- 493 search nodes. -/
theorem piece350 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 11) = true := by
  decide +kernel

/-- 461 search nodes. -/
theorem piece361 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 22) = true := by
  decide +kernel

/-- 456 search nodes. -/
theorem piece366 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 27) = true := by
  decide +kernel

/-- 454 search nodes. -/
theorem piece368 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 29) = true := by
  decide +kernel

/-- 448 search nodes. -/
theorem piece374 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 35) = true := by
  decide +kernel

/-- 610 search nodes. -/
theorem piece378 : loopN (df chkTree 16) 15 2 131073 65537 4 (items.drop 46) = true := by
  decide +kernel

/-- 551 search nodes. -/
theorem piece395 : loopN (df chkTree 16) 14 3 4295163905 131073 1 (items.drop 7) = true := by
  decide +kernel

/-- 472 search nodes. -/
theorem piece399 : loopN (df chkTree 16) 14 3 4295163905 131073 1 (items.drop 11) = true := by
  decide +kernel

/-- 399 search nodes. -/
theorem piece412 : loopN (df chkTree 16) 14 3 4295163905 131073 398 (items.drop 84) = true := by
  decide +kernel

/-- 654 search nodes. -/
theorem piece471 : loopN (df chkTree 16) 12 5 281500746842113 12885164033 464 (items.drop 18) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece484 : loopN (df chkTree 16) 12 5 18447869999386525697 281487861874689 351 (items.drop 15) = true := by
  decide +kernel

/-- 402 search nodes. -/
theorem piece552 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 81) = true := by
  decide +kernel

/-- 380 search nodes. -/
theorem piece574 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 103) = true := by
  decide +kernel

/-- 369 search nodes. -/
theorem piece585 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 114) = true := by
  decide +kernel

/-- 687 search nodes. -/
theorem piece607 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 139) = true := by
  decide +kernel

/-- 595 search nodes. -/
theorem piece630 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 185) = true := by
  decide +kernel

end FPL.Sparse.Census

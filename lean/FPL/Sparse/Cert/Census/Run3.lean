import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 3

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 700 search nodes. -/
theorem piece9 : loopN (df chkTree 11) 10 7 158469623673721482285949583361 65537 64 (items.drop 1) = true := by
  decide +kernel

/-- 600 search nodes. -/
theorem piece11 : loopN (df chkTree 12) 12 5 1209018056149790439571457 1 1 (items.drop 2) = true := by
  decide +kernel

/-- 14 search nodes. -/
theorem piece18 : loopN (df chkTree 11) 9 8 316936829329778534990406483969 4295098369 14 (items.drop 468) = true := by
  decide +kernel

/-- 498 search nodes. -/
theorem piece28 : loopN (df chkTree 13) 13 4 18447869999386460161 1 1 (items.drop 6) = true := by
  decide +kernel

/-- 639 search nodes. -/
theorem piece32 : loopN (df chkTree 13) 13 4 18447869999386460161 1 6 (items.drop 15) = true := by
  decide +kernel

/-- 660 search nodes. -/
theorem piece33 : loopN (df chkTree 13) 13 4 18447869999386460161 1 11 (items.drop 21) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece93 : loopN (df chkTree 14) 12 5 18448151482953170945 131073 280 (items.drop 14) = true := by
  decide +kernel

/-- 604 search nodes. -/
theorem piece96 : loopN (df chkTree 14) 12 5 18448151482953170945 4295098369 3 (items.drop 4) = true := by
  decide +kernel

/-- 468 search nodes. -/
theorem piece116 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 16) = true := by
  decide +kernel

/-- 455 search nodes. -/
theorem piece128 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 28) = true := by
  decide +kernel

/-- 621 search nodes. -/
theorem piece156 : loopN (df chkTree 14) 11 6 36896021473749499905 8590131201 4 (items.drop 2) = true := by
  decide +kernel

/-- 158 search nodes. -/
theorem piece158 : loopN (df chkTree 14) 11 6 36896021473749499905 8590131201 158 (items.drop 324) = true := by
  decide +kernel

/-- 5 search nodes. -/
theorem piece195 : loopN (df chkTree 15) 13 4 281492156841985 131073 5 (items.drop 477) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece203 : loopN (df chkTree 15) 13 4 281492156841985 4295098369 3 (items.drop 12) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece210 : loopN (df chkTree 15) 12 5 844454995230721 4295163905 280 (items.drop 14) = true := by
  decide +kernel

/-- 459 search nodes. -/
theorem piece237 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 24) = true := by
  decide +kernel

/-- 447 search nodes. -/
theorem piece249 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 36) = true := by
  decide +kernel

/-- 446 search nodes. -/
theorem piece250 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 37) = true := by
  decide +kernel

/-- 431 search nodes. -/
theorem piece265 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 52) = true := by
  decide +kernel

/-- 430 search nodes. -/
theorem piece266 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 53) = true := by
  decide +kernel

/-- 417 search nodes. -/
theorem piece279 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 66) = true := by
  decide +kernel

/-- 675 search nodes. -/
theorem piece303 : loopN (df chkTree 16) 16 1 65537 1 9 (items.drop 121) = true := by
  decide +kernel

/-- 639 search nodes. -/
theorem piece324 : loopN (df chkTree 15) 13 4 17180131329 4295098369 6 (items.drop 15) = true := by
  decide +kernel

/-- 455 search nodes. -/
theorem piece367 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 28) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece381 : loopN (df chkTree 16) 15 2 131073 65537 5 (items.drop 58) = true := by
  decide +kernel

/-- 583 search nodes. -/
theorem piece394 : loopN (df chkTree 16) 14 3 4295163905 131073 1 (items.drop 6) = true := by
  decide +kernel

/-- 534 search nodes. -/
theorem piece406 : loopN (df chkTree 16) 14 3 4295163905 131073 3 (items.drop 21) = true := by
  decide +kernel

/-- 682 search nodes. -/
theorem piece408 : loopN (df chkTree 16) 14 3 4295163905 131073 4 (items.drop 28) = true := by
  decide +kernel

/-- 551 search nodes. -/
theorem piece418 : loopN (df chkTree 16) 14 3 4295163905 4295098369 1 (items.drop 7) = true := by
  decide +kernel

/-- 472 search nodes. -/
theorem piece422 : loopN (df chkTree 16) 14 3 4295163905 4295098369 1 (items.drop 11) = true := by
  decide +kernel

/-- 498 search nodes. -/
theorem piece438 : loopN (df chkTree 16) 13 4 12885164033 4295163905 1 (items.drop 6) = true := by
  decide +kernel

/-- 5 search nodes. -/
theorem piece445 : loopN (df chkTree 16) 13 4 12885164033 4295163905 5 (items.drop 477) = true := by
  decide +kernel

/-- 660 search nodes. -/
theorem piece467 : loopN (df chkTree 16) 13 4 281487861874689 281487861809153 11 (items.drop 21) = true := by
  decide +kernel

/-- 699 search nodes. -/
theorem piece472 : loopN (df chkTree 16) 12 5 281500746842113 17180131329 14 (items.drop 9) = true := by
  decide +kernel

/-- 410 search nodes. -/
theorem piece477 : loopN (df chkTree 16) 12 5 562975723552769 12885164033 410 (items.drop 72) = true := by
  decide +kernel

/-- 45 search nodes. -/
theorem piece487 : loopN (df chkTree 16) 12 5 18447869999386525697 18447869999386460161 45 (items.drop 437) = true := by
  decide +kernel

/-- 464 search nodes. -/
theorem piece490 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 19) = true := by
  decide +kernel

/-- 408 search nodes. -/
theorem piece546 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 75) = true := by
  decide +kernel

/-- 392 search nodes. -/
theorem piece562 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 91) = true := by
  decide +kernel

/-- 389 search nodes. -/
theorem piece565 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 94) = true := by
  decide +kernel

/-- 360 search nodes. -/
theorem piece594 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 123) = true := by
  decide +kernel

/-- 357 search nodes. -/
theorem piece597 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 126) = true := by
  decide +kernel

end FPL.Sparse.Census

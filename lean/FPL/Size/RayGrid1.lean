import FPL.Size.RayForm

namespace FPL.Size.Ray
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

theorem cell4 (u : Bool) : check (rect true u 0 173 163 271) = true := by
  cases u <;> decide +kernel

theorem cell5 (u : Bool) : check (rect true u 173 206 163 236) = true := by
  cases u <;> decide +kernel

theorem cell6 (u : Bool) : check (rect true u 173 206 236 247) = true := by
  cases u <;> decide +kernel

theorem cell7 (u : Bool) : check (rect true u 173 206 247 271) = true := by
  cases u <;> decide +kernel

theorem cell8 (u : Bool) : check (rect true u 206 217 163 230) = true := by
  cases u <;> decide +kernel

theorem cell9 (u : Bool) : check (rect true u 206 217 230 237) = true := by
  cases u <;> decide +kernel

theorem cell10 (u : Bool) : check (rect true u 206 217 237 246) = true := by
  cases u <;> decide +kernel

theorem cell11 (u : Bool) : check (rect true u 206 217 246 271) = true := by
  cases u <;> decide +kernel

theorem cell12 (u : Bool) : check (rect true u 217 238 163 226) = true := by
  cases u <;> decide +kernel

end FPL.Size.Ray

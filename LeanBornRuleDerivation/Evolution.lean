/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in LICENSE-LeanPool.
Authors: G. D. Partin
-/


import C19Core.Extensions.InfiniteDynamics

/-! # The free C19 Cauchy problem -/


namespace C19Born

export LeanEinstein.Stage1.InfiniteDynamics (Field Step adj area_pair lap areaLap gradP gradC
  gradient advance next next_step unique_step run free unique_run)

end C19Born

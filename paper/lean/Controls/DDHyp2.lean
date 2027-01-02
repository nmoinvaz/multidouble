import ExpansionBounds.DDHyp2

/-!
# Controls of the constants of `DD::sinh` and `DD::cosh`

Each claim below is one of the kernel's checks of `DDHyp2.lean` with a wrong number or a shorter series, and the kernel
proves its negation.
-/

namespace ExpansionBounds

set_option maxHeartbeats 4000000 in
/-- the series of `sinh` is not shown to be within `9.44u²` -/
example : ¬ SinhOk 17 (944 / 100) := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- three terms fewer do not give `9.83u²` for `sinh` -/
example : ¬ SinhOk 14 (983 / 100) := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- the series of `cosh` is not shown to be within `7.09u²` -/
example : ¬ CoshOk 15 (709 / 100) := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- three terms fewer do not give `8.96u²` for `cosh` -/
example : ¬ CoshOk 12 (896 / 100) := by decide +kernel

end ExpansionBounds

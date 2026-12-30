import Uniform2752RetainDeleteN3
import Uniform2752RetainDeleteN9
import Uniform2752RetainDeleteN15
import Uniform2752RetainDeleteN20
import Uniform2752RetainDeleteN24
import Uniform2752RetainDeleteN28
import Mathlib.Tactic.IntervalCases

namespace Uniform2752.Retain.Delete
set_option autoImplicit false

theorem checked_all (n : ℕ) (hn : n ≤ 28) : check n = true := by
  interval_cases n
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28

end Uniform2752.Retain.Delete

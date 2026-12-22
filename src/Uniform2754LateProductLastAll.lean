import Uniform2754LateProductLast28
import Uniform2754LateProductLast27
import Uniform2754LateProductLast26
import Uniform2754LateProductLast25
import Uniform2754LateProductLast24
import Uniform2754LateProductLast23
import Uniform2754LateProductLast22
import Uniform2754LateProductLast21
import Uniform2754LateProductLast20
import Uniform2754LateProductLast19
import Uniform2754LateProductLast18
import Uniform2754LateProductLast17
import Uniform2754LateProductLast16
import Uniform2754LateProductLast15
import Uniform2754LateProductLast14
import Uniform2754LateProductLast13
import Uniform2754LateProductLast12
import Uniform2754LateProductLast11
import Uniform2754LateProductLast10
import Uniform2754LateProductLast9
import Uniform2754LateProductLast8
import Uniform2754LateProductLast7

namespace Uniform2754.LateProduct

theorem terminal_all {n u c : Nat} (hu : u = 16 ∨ u = 32 ∨ u = 64) (lo : 7 ≤ n)
    (hn : n ≤ 28) (hc : c < 2) : terminalCheck n u c = true := by
  have : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact last_7 hu hc
  · exact last_8 hu hc
  · exact last_9 hu hc
  · exact last_10 hu hc
  · exact last_11 hu hc
  · exact last_12 hu hc
  · exact last_13 hu hc
  · exact last_14 hu hc
  · exact last_15 hu hc
  · exact last_16 hu hc
  · exact last_17 hu hc
  · exact last_18 hu hc
  · exact last_19 hu hc
  · exact last_20 hu hc
  · exact last_21 hu hc
  · exact last_22 hu hc
  · exact last_23 hu hc
  · exact last_24 hu hc
  · exact last_25 hu hc
  · exact last_26 hu hc
  · exact last_27 hu hc
  · exact last_28 hu hc

#print axioms terminal_all
end Uniform2754.LateProduct

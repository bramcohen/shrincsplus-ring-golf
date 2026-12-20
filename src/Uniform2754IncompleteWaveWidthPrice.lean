import Uniform2754IncompleteWaveStripBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
def edgeCount (inner : Bool) (d : ℕ) := 1 + 2^(d-2-inner.toNat)
def middleCount (inner : Bool) (d : ℕ) := 2^(d-1-inner.toNat)-1
def widthPrice (d : ℕ) : ℚ := 3 * 2^d / 2048

theorem widthLe {inner : Bool} {d h : ℕ} (lo : 2+inner.toNat ≤ d) (hi : d ≤ 8)
    (age : 9 ≤ h) :
    stripPrice (edgeCount inner d) (h-(d-1)) +
      (if h = 9 then 0 else stripPrice (middleCount inner d) (h-d)) ≤ widthPrice d := by
  have e : edgeCount inner d * 2^(11-d) ≤ 2049 := by
    cases inner <;> simp at lo <;> interval_cases d <;> decide
  have m : middleCount inner d * 2^(10-d) ≤ 2049 := by
    cases inner <;> simp at lo <;> interval_cases d <;> decide
  have low : 2 ≤ d := by omega
  split
  next eq =>
    rw [add_zero]
    have u : edgeCount inner d * 2^(10-d) ≤ 2049 :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 10-d ≤ 11-d))) e
    refine le_trans (stripBound (by omega) u) ?_
    interval_cases d <;> norm_num [widthPrice]
  refine le_trans (add_le_add (stripBound (by omega) e) (stripBound (by omega) m)) ?_
  interval_cases d <;> norm_num [widthPrice]

#print axioms widthLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

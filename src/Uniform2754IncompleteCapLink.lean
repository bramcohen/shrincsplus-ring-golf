import Uniform2754IncompleteCap
import Alias29WaveSpan
import Alias29WaveNumbers
/-!
The capacity function bounds the reconstructed sites of a window (judeallred-f1, CH40b).

`cap_capacity`: with at most 28 helpers, the number of known sites at level `t` whose frame at
height `h` falls in a window of `w` consecutive positions (`Wave.localKnown p f t h l w`) is at most
`IncompleteCap.cap 28 t w`, at each of the thirteen points `(t, w)` where the slots of the
Incomplete suffix read the capacity.  This is the link `CapIsCapacity` named in
`IncompleteClosed29`, at the points read.

Proof.  `Alias29WaveSpan.span` bounds the count by `Wave.window q z n w` at level `46 - n` for any
valid packed bound `z` (`Wave.valid q z`), and `Alias29WaveNumbers.valid28` is that validity at
load 28.  `window_eq` is thirteen kernel checks that `Wave.window 28 cap28 (46 - t) w` equals
`IncompleteCap.cap 28 t w` at the points.

The two functions are the same recurrence with the level counted from the other end: `window` at
`n` is the source's `cap` at `t = 46 - n`, and `Wave.bound cap28 n` is the source's `total(28, t)`.
Only the thirteen points are proved equal here; the general identity is not needed by the slots.

This module imports `Alias29WaveNumbers`, so it can be checked only in a tree that has the
generated tables.
-/
namespace Uniform2754.IncompleteCapLink

open Short2755.Primary.RootGame.Alias29 Short2755.Primary.RootGame.Alias29.Contacts

/-- The points where the slots read the capacity. -/
def ReadAt (t w : ℕ) : Prop :=
  (39 ≤ t ∧ t ≤ 45 ∧ w = 256) ∨ (40 ≤ t ∧ t ≤ 45 ∧ w = 1024) ∨ (t = 45 ∧ w = 512)

/-- At the points, the window bound of the wave is the capacity function. -/
theorem window_eq (t w : ℕ) (hp : ReadAt t w) :
    Wave.window 28 Wave.cap28 (46 - t) w = IncompleteCap.cap 28 t w := by
  rcases hp with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩
  · interval_cases t <;> decide +kernel
  · interval_cases t <;> decide +kernel
  · decide +kernel

/-- **The capacity bounds the known sites of a window**, at the points the slots read. -/
theorem cap_capacity {H : Type} [Fintype H] (p : Tapes H) (f : FrameOf) (hq : Fintype.card H ≤ 28)
    (t w : ℕ) (hp : ReadAt t w) (h : ℕ) (l : ℤ) :
    (Wave.localKnown p f t h l w).card ≤ IncompleteCap.cap 28 t w := by
  have ht : 39 ≤ t ∧ t ≤ 45 := by
    rcases hp with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨rfl, _⟩ <;> omega
  have key := Wave.span p f hq Wave.valid28 (46 - t) (by omega) h l w
  rw [show 46 - (46 - t) = t by omega, window_eq t w hp] at key
  exact key

#print axioms window_eq
#print axioms cap_capacity

end Uniform2754.IncompleteCapLink

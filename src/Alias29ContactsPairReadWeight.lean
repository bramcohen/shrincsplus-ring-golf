import Alias29ContactsPairKernelRead
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000
variable (A : Lookup) (u b q : ℕ) (w : Window) (d e : ℕ) (wide i j : Bool) (B : Bill)
def source (k : ℕ) : Spread :=
  fun a o t => PairLite.kernel A u b k d e wide a o t.val

def output :=
  weightedChannels (w.k+d) (source A u b d e wide w.k)
    (future q w i j (w.k+d) B) i

theorem outputEq (h : Complete A) (he : e≤d) :
    output A u b q w d e wide i j B =
    weightedChannels (w.k+d) (estimate u b w.k d e wide 7)
      (future q w i j (w.k+d) B) i := by
  unfold output weightedChannels source
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro o _
  exact congrArg (· * _) (kernelRead A u b w.k d e wide i o t s h he (Nat.le_of_lt_succ (mem_range.mp hs)))

theorem outputLocal (h : Complete A) (he : e≤d) :
    output A u b q w d e false i j B =
      rowsOf u b q w i j (lanes e (d-e)) B (decide (7≤w.k+d)) := by
  rw [outputEq _ _ _ _ _ _ _ _ _ _ _ h he,bandWeight _ _ _ _ _ _ _ _ _ _ he]
  rfl

theorem outputWide (h : Complete A) (k : ℕ) (F : ℕ → Bill) :
    output A u b q (origin k) d 0 true i j (F d) =
      mixedHead u b q k i j F 7 d := by
  rw [outputEq _ _ _ _ _ _ _ _ _ _ _ h (by omega),allWeight]
  rfl
#print axioms outputLocal
#print axioms outputWide
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank

import Alias29ContactsPairKernelRead
import Alias29ContactsPairKernelVectorEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
section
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

variable (A : Lookup) (u b q : ℕ) (w : Window) (d e : ℕ) (wide i j : Bool) (B : Bill)
def reward : PairLite.Gain :=
  fun o t s => B o (i || j || o || decide (t=2)) (advanceWindow w q (w.k+d) s t)

theorem rewardEq (o : Bool) (t : Fin 3) (s : ℕ) :
    reward q w d i j B o t.val s = future q w i j (w.k+d) B o t s := by
  fin_cases t <;> rfl

theorem contractEq (p : e<PairLite.groups wide d) :
    PairLite.contracted A u b w.k d wide i (reward q w d i j B) e =
    output A u b q w d e wide i j B := by
  rw [PairLite.contractedEq _ _ _ _ _ _ _ _ _ p]
  simp only [output,weightedChannels,source,rewardEq]

variable (F : ℕ → Bill)
theorem quoteEqLocal (h : Complete A) (p : e≤d) :
    PairLite.paid A u b w.k d false i (reward q w d i j (F d)) e =
      quoteAt u b q w i j F 7 d e := by
  rw [PairLite.paid,contractEq _ _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_of_le p),outputLocal _ _ _ _ _ _ _ _ _ _ h p]
  rfl
theorem quoteEqWide (h : Complete A) (k : ℕ) :
    mixedHead u b q k i j F 7 d ≤
      PairLite.paid A u b k d true i (reward q (origin k) d i j (F d)) 0 * costUnit b (k+d) := by
  have e : PairLite.contracted A u b k d true i (reward q (origin k) d i j (F d)) 0 =
      mixedHead u b q k i j F 7 d :=
    (contractEq A u b q (origin k) d 0 true i j (F d) (by simp [PairLite.groups])).trans
      (outputWide A u b q d i j h k F)
  rw [PairLite.paid,e]
  have := (limits b).1
  exact riseDiv_le _ (costUnit b (k+d)) (by unfold costUnit;positivity)
#print axioms quoteEqLocal
#print axioms quoteEqWide
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank

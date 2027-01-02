import Alias29ContactsPairMerge
import Alias29ContactsPairWideSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10700
section
variable (u b k d : ℕ) (i out : Bool) (a : Fin 3) (R : ℕ)
def mixChannel (coarse : Bool) (s : ℕ) :=
  mix d fun e => channel u b k (lanes e (d-e)) coarse i out s a
def mergeEval :=
  ∑ w : Mask, if pending w=out then
    lineItem (needMask i w) (mixedFree u b k d (needMask i w) false R)
      (mixedFree u b k d (needMask i w) true R) a else 0

theorem popSplit (e : ℕ) (he : e≤d) :
    populationSize k (lanes e (d-e)) = k+d := by simp [populationSize,lanes];omega

theorem mixPoly (coarse : Bool) :
    poly (k+d+1) R (mixChannel u b k d i out a coarse) =
      mix d (fun e => channelEval u b k (lanes e (d-e)) coarse i out a R) := by
  simp only [poly,mixChannel,mix,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [←channelPoly,popSplit k d e (Nat.le_of_lt_succ (mem_range.mp he)),poly,mul_sum]
  simp only [mul_assoc]

theorem freeThin (e : ℕ) (m : Mask) :
    freeCode u b k (lanes e (d-e)) m true R ≤
    freeCode u b k (lanes e (d-e)) m false R := by
  let n := lanes e (d-e)
  have y (v : Bool) := polyCoeff u b k n m v ∅ true R
  simp only [evalAt,if_true] at y
  rw [←y,←y]
  exact sum_le_sum fun s hs => Nat.mul_le_mul_right _ (coeffThin _ _ _ _ _ _ _ s (mem_range.mp hs))

theorem mergedPoly :
    poly (k+d+1) R (mixChannel u b k d i out a true) = mergeEval u b k d i out a R := by
  rw [mixPoly]
  simp only [mix,channelEval,evalAt,if_true,mul_sum,mergeEval]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  split
  · rw [←mergedFree,←mergedFree]
    exact mixLine d (needMask i w) _ _ a (fun e _ => freeThin u b k d R e (needMask i w))
  simp

theorem readMerged (s : ℕ) (h : mergeEval u b k d i out a 1<R) (hs : s<k+d+1) :
    unpack R (mergeEval u b k d i out a R) s = mixChannel u b k d i out a true s := by
  rw [←mergedPoly] at h ⊢
  exact polyExtract h hs
#print axioms readMerged
end

abbrev Spread := Bool → Bool → Fin 3 → ℕ → ℕ
def weightedChannels (A : ℕ) (c : Spread) (F : Bool → Fin 3 → ℕ → ℕ) (i : Bool) :=
  ∑ s ∈ range (A+1), ∑ a, ∑ out, c i out a s * F out a s
def bandSpread (u b k d e cut : ℕ) : Spread :=
  fun i out a s => channel u b k (lanes e (d-e)) (decide (cut≤k+d)) i out s a
def allSpread (u b k d cut : ℕ) : Spread :=
  fun i out a => mixChannel u b k d i out a (decide (cut≤k+d))
def future (q : ℕ) (w : Window) (i j : Bool) (A : ℕ) (B : Bill) :=
  fun out (a : Fin 3) s => B out (markNext i j out a) (advanceWindow w q A s a.val)

theorem bandWeight (u b q : ℕ) (w : Window) (i j : Bool) (B : Bill) (cut d e : ℕ) (he : e≤d) :
    rowsOf u b q w i j (lanes e (d-e)) B (decide (cut≤w.k+d)) =
      weightedChannels (w.k+d) (bandSpread u b w.k d e cut) (future q w i j (w.k+d) B) i := by
  rw [rowsOf,popSplit w.k d e he]
  rfl

theorem allWeight (u b q k : ℕ) (i j : Bool) (B : ℕ → Bill) (cut d : ℕ) :
    mixedHead u b q k i j B cut d =
      weightedChannels (k+d) (allSpread u b k d cut) (future q (origin k) i j (k+d) (B d)) i := by
  rw [mixedHead]
  apply Eq.trans (b:= ∑ e ∈ range (d+1), d.choose e *
    weightedChannels (k+d) (bandSpread u b k d e cut) (future q (origin k) i j (k+d) (B d)) i)
  · apply sum_congr rfl
    intro e he
    exact congrArg (d.choose e * ·) (bandWeight u b q (origin k) i j (B d) cut d e
      (Nat.le_of_lt_succ (mem_range.mp he)))
  simp only [weightedChannels,allSpread,mixChannel,mix,bandSpread,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
#print axioms allWeight
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

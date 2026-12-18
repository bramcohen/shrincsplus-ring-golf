import Uniform2754ChainBinsStack
import Uniform2754SmallRowShape
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Uniform2754.Small.Digits Uniform2754.ChainCompact.Page.Rows
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2100000

def accept (j n : ℕ) (v : List ℤ) : Bool :=
  (List.range (width n)).all fun i =>
    let (k,t,l,r) := slot n i
    decide (v.getD i 0 = (Uniform2754.Small.Digits.target n (blob j k r (t+l)) : ℤ))

def passes (j n : ℕ) :=
  accept j n (whole (rowWidth j) (rowBlock j) n) = true

theorem accepted (j n k t r : ℕ) (h : passes j n)
    (hr : usedRole r) (ht : t < 4) (hn : n = k+(t+1)) :
    Uniform2754.Small.Digits.result (rowWidth j) (rowBlock j) k t 1 r =
      (Uniform2754.Small.Digits.target n (blob j k r (t+1)) : ℤ) := by
  obtain ⟨a,c⟩ := roleSlot r hr
  have hlt : 5*t+slotRole r < 5 * min 4 n := by omega
  have q : slot n (5*t+slotRole r) = (k,t,1,r) := by
    rw [slot,if_neg hlt.ne,show (5*t+slotRole r)/5=t by omega,
      show (5*t+slotRole r)%5=slotRole r by omega,c,show n-(t+1)=k by omega]
  have eq := List.all_eq_true.mp h _ (List.mem_range.mpr
    (show 5*t + slotRole r < width n from hlt.trans (Nat.lt_succ_self _)))
  rw [←marked (rowWidth j) (rowBlock j) n k t r hr ht hn]
  simpa only [q,decide_eq_true_eq] using eq

theorem rowShape (j : ℕ) (ok : ∀ n ≤ 8, passes j n) : RowShape j := by
  intro k hk m hm cap _
  constructor
  · cases m with
    | zero =>
      have eq := List.all_eq_true.mp (ok k hk) _ (List.mem_range.mpr
        (show 5 * min 4 k < width k from Nat.lt_succ_self _))
      have q : slot k (5 * min 4 k) = (k,0,0,0) := by simp [slot]
      rw [confirms,decide_eq_true_eq,←single (rowWidth j) (rowBlock j) k]
      simpa only [q,decide_eq_true_eq,Nat.add_zero] using eq
    | succ t =>
      rw [confirms,decide_eq_true_eq,zeroRole]
      exact accepted _ _ _ _ _ (ok _ cap) (Or.inl rfl) (by omega) rfl
  intro pos _ r hr
  cases m with
  | zero => omega
  | succ t =>
    rw [confirms,decide_eq_true_eq,Nat.succ_sub_one]
    exact accepted _ _ _ _ _ (ok _ cap) (Or.inr hr) (by omega) rfl

#print axioms rowShape
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch

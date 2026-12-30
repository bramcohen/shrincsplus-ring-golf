import ShrinkGuardKey2752

/-! Shrink2752.md, Regroup guard slices by the unused coordinate. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.GuardSchedule
open Uniform2754.ChainCompact
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

def target (n : ℕ) (a : Mix.State) : Mix.State :=
  ⟨a.k,a.w,n-Mix.count a,a.x,a.y⟩

def source (n : ℕ) (s : Mix.State) : Mix.State :=
  ⟨s.k,s.h,s.w,n-Mix.count s,s.x⟩

theorem source_count (n : ℕ) (s : Mix.State) (h : Mix.count s ≤ n) :
    Mix.count (source n s) ≤ n := by
  simp only [source, Mix.count] at *
  omega

theorem recover (n : ℕ) (s : Mix.State) (h : Mix.count s ≤ n) :
    target n (source n s) = s := by
  rcases s with ⟨k,x,y,a,b⟩
  simp [target, source, Mix.count] at *
  omega

def reverseAt (n : ℕ) (sb : NatBank) (i : ℕ) :=
  let s := getState sb i
  decide (Mix.count s ≤ n ∧ Mix.rank n s = i)

def scheduled (n : ℕ) (sb : NatBank) (p : ℕ → Bool) (i : ℕ) :=
  canonNat (Mix.rank n (target n (getState sb i))) p

theorem covers (n : ℕ) (sb : NatBank) (p : ℕ → Bool)
    (inv : checkRankInv n sb = true)
    (rev : checkRange 0 (numStates n) (reverseAt n sb) = true)
    (h : checkRange 0 (numStates n) (scheduled n sb p) = true) :
    checkRange 0 (numStates n) p = true := by
  refine checkRange_of_forall fun i hi => ?_
  have r := checkRange_zero rev hi
  simp only [reverseAt, decide_eq_true_eq] at r
  obtain ⟨j, hj⟩ := rank_state_inv inv (source_count n _ r.1)
  have t := checkRange_zero h j
  rw [scheduled, canonNat_eq, hj, recover n _ r.1, r.2] at t
  exact t

theorem guards (n q : ℕ) (order sb g : NatBank) (b : PairBank)
    (inv : checkRankInv n order = true)
    (rev : checkRange 0 (numStates n) (reverseAt n order) = true)
    (h : checkRange 0 (numStates n) (scheduled n order (keyedAt q sb g b)) = true) :
    checkRange 0 (numStates n) (checkGuardAt q sb g b) = true := by
  have t := covers n order _ inv rev h
  rw [keyedAt_eq] at t
  exact checkRange_of_forall fun i hi => packed_sound q sb g b i (checkRange_zero t hi)

#print axioms source_count
#print axioms recover
#print axioms covers
#print axioms guards
end Uniform2754.ChainDetailed.Product.CellCommon.GuardSchedule

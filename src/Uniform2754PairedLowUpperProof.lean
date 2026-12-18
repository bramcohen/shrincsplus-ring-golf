import Uniform2754PairedLowJoinedEq
namespace Alias29.PairLite.Tape.P1
open FastRows Finset Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

def Dominates (u b k d : ℕ) (i : Bool) (U : ℕ → ℕ) :=
  ∀ e, e≤d → ∀ j, j<nr k d → weights registered u b k d false i e j ≤ U j

theorem feeMono (u b k d : ℕ) (i : Bool) {U : ℕ → ℕ}
    (h : Dominates u b k d i U) (G : Gain) (e : ℕ) (he : e≤d) :
    slabPay registered u b k d false i G e ≤ roundUp
      (dot (stride k d) 1 (nr k d) (fun _ => U) (flat G) 0) (unit b (k+d)) := by
  rw [slabPayEq registered registered_ok,paid,contracted,
    dotEq _ _ _ _ _ _ (show e<groups false d from Nat.lt_succ_of_le he),
    dotEq _ _ _ _ _ _ (by decide)]
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  exact sum_le_sum fun j hj => Nat.mul_le_mul_right _ (h e he j (mem_range.mp hj))

theorem peakBound {F : ℕ → ℕ} {d a : ℕ} (h : ∀ e, e≤d → F e≤a) :
    peak F d ≤ a := by
  induction d with
  | zero => exact h 0 le_rfl
  | succ d ih => rw [peak];exact max_le (h _ le_rfl) (ih fun e he => h e (by omega))

theorem chargeBound (u b k d f : ℕ) (B : Rates) {U : ℕ → ℕ}
    (h : Dominates u b k d (decide (f=2)) U) :
    tailCost registered u b B f k d ≤ roundUp
      (dot (stride k d) 1 (nr k d) (fun _ => U)
        (flat (gain B true (if f=2 then 1 else f) (k+d) 0 0)) 0) (unit b (k+d)) := by
  rw [sharedGain]
  exact peakBound fun e he => feeMono u b k d _ h _ e he

theorem packedBound (u b k d f : ℕ) (B : Rates) {U : ℕ → ℕ} {A P : ℕ}
    (h : Dominates u b k d (decide (f=2)) U)
    (a : acc U (nr k d) = A) (p : rows (stride k d) (nr k d) (fun _ => U) 1 = P)
    (cap : A * acc (flat (gain B true (if f=2 then 1 else f) (k+d) 0 0)) (nr k d) < 2^(stride k d)) :
    tailCost registered u b B f k d ≤ roundUp
      (field (stride k d) (P * forward (stride k d) (flat (gain B true
        (if f=2 then 1 else f) (k+d) 0 0)) (nr k d)) (nr k d - 1)) (unit b (k+d)) := by
  have t := chargeBound u b k d f B h
  have e : sumRows 1 (nr k d) (fun _ => U) = A := by simp only [sumRows,acc,zero_add,a]
  rw [dot,e,if_pos cap,vec,p,Nat.mul_zero,zero_add] at t
  exact t
#print axioms packedBound
end Alias29.PairLite.Tape.P1

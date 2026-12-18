import FlowKeys
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

def digits (b : Bool) := if b then range 54 else ({0} : Finset ℕ)

variable (c : Table) (q : ℕ) (b : Bool)

def nextCost (n t : ℕ) (m : Middle) (j : ℕ) :=
  ∑ i ∈ range (m.k+m.r+1), ∑ d ∈ digits b,
    decode c.scale (c.shift b t m.k m.r i d) *
      future c q b n (t+1) (advance t m i) (min 242 (j+d))

theorem nextNN (n t : ℕ) (m : Middle) (j : ℕ) : 0 ≤ nextCost c q b n t m j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (decodeNN _ _) (futureNN _ _ _ _ _ _ _)

theorem expand (n t : ℕ) (a : State) (j : ℕ) (h : n+t=13) :
    future c q b (n+1) t a j =
      ∑ r ∈ activeRows q t a, decode c.scale (c.link b t a r) *
        nextCost c q b n t (mid q t a r) j := by
  have e :
      future c q b (n+1) t a j =
        ∑ u ∈ choices q t a, ∑ d ∈ digits b,
          toll c b t u d * future c q b n (t+1) (u.after q) (min 242 (j+d)) := by
    cases b <;> simp only [future,digits,Bool.false_eq_true,if_true,if_false,sum_singleton,
      highBill,lowBill] <;> rfl
  rw [e, splitChoices]
  refine sum_congr rfl fun r _ => ?_
  rw [nextCost,kMid,rMid,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun d _ => by rw [sameKey _ _ _ _ _ _ _ _ _ h,←mul_assoc];rfl
#print axioms expand
end
end Short2755.Primary.Trio.Track.Block.Flow

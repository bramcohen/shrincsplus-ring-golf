import HeavyGrowth2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def gross (v : Move) : ℚ :=
  (v.weight : ℚ) / 2^v.shift * (if v.pending then 5 else 1)

def grossList (l : List Move) := (l.map gross).sum

theorem gross_append (a b : List Move) :
    grossList (a ++ b) = grossList a + grossList b := by simp [grossList]

theorem gross_upper (r : Row) (t : ℕ) (s : State) (d : Transition) :
    stepValue rankPrice r t s pendingWeight d ≤ gross d.2 := by
  unfold stepValue
  dsimp only
  exact mul_le_mul_of_nonneg_right (amount_cap _ _ _ _ _)
    (zero_le_one.trans (weight_one (target r t (s.reset r t) d.1 d.2)))

def singles (next w d near far : ℕ) (p rebate : Bool) :=
  [Move.mk next false 0 p .skip (w*(near+far)) (d+49) true,
   Move.mk next false 0 true .leave (w*far) (d+48+(rebate && !p).toNat) true,
   Move.mk (next+1) false 0 p .join (w*near) (d+49) true]

theorem singles_bound (next w d near far : ℕ) (p rebate : Bool) :
    grossList (singles next w d near far p rebate) ≤
      (w:ℚ) / 2^d * ((near:ℚ)/2^48 + 3*((far:ℚ)/2^48)/2) := by
  have small : ((w*far : ℕ) : ℚ) / 2^(d+48+(rebate && !p).toNat) ≤
      ((w*far : ℕ) : ℚ) / 2^(d+48) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  simp only [grossList,singles,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    gross,Bool.false_eq_true,if_false,mul_one,add_zero]
  refine (add_le_add le_rfl (add_le_add small le_rfl)).trans_eq ?_
  push_cast
  rw [pow_add,pow_add]
  ring

theorem pair_bound (next add w d inner outer : ℕ) (p : Bool) :
    gross (Move.mk next true add p .skip (w*inner*outer) (d+96) true) =
      (w:ℚ)/2^d * (5*((inner:ℚ)/2^48)*((outer:ℚ)/2^48)) := by
  simp only [gross,if_true,Nat.cast_mul,pow_add]
  ring

theorem direct_bound (r : Row) (t : ℕ) (s : State) (a : Bool) (next w d size : ℕ) :
    grossList (singles next w d (s.total r t a t 2049 size) (s.total r t a t 1024 size)
      s.pending (rebate r t s)) ≤ (w:ℚ)/2^d * (size * directRate r t) := by
  refine (singles_bound ..).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have x := total_rate r s t a t 2049 size
  have y := total_rate r s t a t 1024 size
  unfold directRate
  linarith

#print axioms gross_append
#print axioms gross_upper
#print axioms singles_bound
#print axioms pair_bound
#print axioms direct_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

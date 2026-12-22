import Uniform2754IncompleteD1EarlyReward
import Uniform2754IncompleteD1StartIncoming

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.Thinning (startUnit firstMass startIncoming chooseFast)
set_option Elab.async false

def firstPaid (r : Row) (k j : ℕ) :=
  if k = 0 then 0 else
  if j = k then r.lanes.factorial * ceilDiv (startUnit r.lanes r.width k) (2^k)
  else firstMass r.lanes r.width k j

theorem chooseFastEq (q k : ℕ) : chooseFast q k = choose q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [chooseFast,ih,choose,choose,List.range_succ (n:=k),List.foldl_append]
    rfl

theorem firstRatio {r : Row} (hq : r.lanes ≤ 28)
    (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64)
    {k j : ℕ} (hk : k ≤ r.lanes) (hj : j ≤ k) (nz : k ≠ 0) :
    (r.lanes.factorial : ℚ) * startUnit r.lanes r.width k * k.choose j / 2^k ≤ firstPaid r k j := by
  rw [firstPaid,if_neg nz]
  split
  · rename_i e
    subst j
    rw [Nat.choose_self,Nat.cast_one,mul_one,Nat.cast_mul,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [←Nat.cast_ofNat (R:=ℚ) (n:=2),←Nat.cast_pow]
    exact ceilDiv_bound _ (by positivity)
  · rename_i ne
    rw [div_le_iff₀ (by positivity),mul_comm _ ((2:ℚ)^k)]
    exact_mod_cast startIncoming hq hu hk (lt_of_le_of_ne hj ne)

theorem firstStepEq {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64) (last : 0 < r.last)
    (f : State → ℚ) (k : ℕ) :
    step rankPrice r 0 f (rootState k) = ∑ j ∈ range (k+1), (k.choose j : ℚ) *
      (if k = 0 then 0 else (1 / 2^k : ℚ) * f (firstTarget r k j)) := by
  let s := (rootState k).reset r 0
  have c : s.center = k := by unfold s State.reset; split <;> rfl
  have m : s.marks = {} := by unfold s State.reset; split <;> rfl
  rw [splitStep r 0 f s _ rfl,m,c]
  simp only [splitMarks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    List.length_nil,Nat.sub_zero,binomial]
  apply sum_congr rfl
  exact fun j _ => congrArg ((k.choose j : ℚ) * ·) (earlyReward lo hi last f k j)

#print axioms firstRatio
#print axioms firstStepEq

def firstEval (r : Row) (f : State → ℚ) :=
  (∑ k ∈ range (r.lanes+1), ∑ j ∈ range (k+1),
    (firstPaid r k j : ℚ) * f (firstTarget r k j)) / r.lanes.factorial

theorem initialValue (r : Row) (f : State → ℚ) :
    value f (initial r) =
      ∑ k ∈ range (r.lanes+1), (startUnit r.lanes r.width k : ℚ) * f (rootState k) := by
  rw [initial,value,List.map_map,←List.sum_toFinset _ List.nodup_range]
  have eq : (List.range (r.lanes+1)).toFinset = range (r.lanes+1) := by ext; simp
  rw [eq]
  apply sum_congr rfl
  intro k _
  rw [startUnit,chooseFastEq]
  rfl

theorem firstPass {r : Row} (hq : r.lanes ≤ 28) (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64)
    (last : 0 < r.last) (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) :
    value (step rankPrice r 0 f) (initial r) ≤ firstEval r f := by
  have pos : 0 < (r.lanes.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  rw [initialValue,firstEval,le_div_iff₀ pos,mul_comm,mul_sum]
  apply sum_le_sum
  intro k hk
  rw [firstStepEq (by omega) (by omega) last f k,mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  by_cases h : k = 0
  · simp [h,firstPaid]
  rw [if_neg h]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (firstRatio hq hu (Nat.le_of_lt_succ (mem_range.mp hk))
      (Nat.le_of_lt_succ (mem_range.mp hj)) h) (nn (firstTarget r k j)))
  ring

#print axioms firstPass
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

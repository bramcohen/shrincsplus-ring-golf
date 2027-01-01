import Uniform2754LatePrefixRankBound
import Uniform2754LatePrefixStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


theorem rank_count_cap (b f : ℕ) (l : List ℕ) :
    (rankCount b f l).toNat ≤ wordCount b ^ (l.length+1) := by
  have h : rankCount b f l ≤ ((wordCount b ^ (l.length+1) : ℕ) : ℤ) := by
    rw [rankCount_eq]
    calc
      _ ≤ ∑ _ : Index b, ((Fintype.card (Fin l.length → Index b) : ℕ) : ℤ) := by
        refine sum_le_sum fun z _ => ?_
        rw [RankMask.score_eq]
        exact Int.ofNat_le.mpr (card_le_univ _)
      _ = _ := by
        simp [Index,Fintype.card_fun,pow_succ,mul_comm]
  omega

theorem rank_cap (t : ℕ) (last : Bool) (l : List ℕ) : rankPrice t last l ≤ unit := by
  unfold rankPrice
  split
  · exact le_rfl
  · let d := wordCount (t/4) ^ (l.length+1)
    have pos : 0 < wordCount (t/4) := by unfold wordCount; split_ifs <;> decide
    have hd : 0 < d := by unfold d; positivity
    let f := if last then 2^(t%4) else 0
    have le := Nat.mul_le_mul_right unit (rank_count_cap (t/4) f l)
    change (rankCount (t/4) f l).toNat * unit ≤ d * unit at le
    change ceilDiv ((rankCount (t/4) f l).toNat * unit) d ≤ unit
    unfold ceilDiv
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd,Nat.succ_mul,Nat.mul_comm unit]
    omega

theorem multiplier_cap (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) :
    multiplier rankPrice r t s m v ≤ 1 := by
  unfold multiplier
  dsimp only
  split
  · apply (div_le_one (by unfold unit; positivity : (0:ℚ) < unit)).mpr
    exact_mod_cast rank_cap _ _ _
  · exact le_rfl

theorem amount_cap (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) :
    amount rankPrice r t s m v ≤ v.weight / (2:ℚ)^v.shift := by
  unfold amount
  exact mul_le_of_le_one_right (by positivity) (multiplier_cap _ _ _ _ _)

#print axioms rank_count_cap
#print axioms rank_cap
#print axioms multiplier_cap
#print axioms amount_cap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

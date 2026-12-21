import Uniform2754IncompleteD1TerminalClass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def terminalWeight (r : Row) (s : State) :=
  if s.pending then (if rebate r r.last s then 5 else 18) else 4

def terminalFactor (r : Row) (s : State) :=
  (rankPrice r.last true (finalMasks r s) : ℚ) / 2^(s.center+2+48)

theorem terminalReward (r : Row) (s : State) (z : ℕ × ℕ) (extra w : ℕ)
    (he : s.pending = false → extra = 0) :
    reward rankPrice r r.last (payout z) s s.marks (terminalMove s extra w) =
      w * (terminalFactor r s * (if terminalClass s = z then 1 else 0)) := by
  rw [reward,payout,terminalTarget r s extra w he,amount,multiplier]
  have h : closing r r.last = true := by simp [closing]
  rw [if_pos h,terminalFactor,←mul_assoc,div_mul_div_comm,unit,Nat.cast_pow,
    Nat.cast_ofNat,beq_self_eq_true,←pow_add,←mul_div_assoc]
  rfl

theorem terminalPayout (r : Row) (s : State) (z : ℕ × ℕ) :
    closingValue r r.last (payout z) s s.center =
      terminalWeight r s * (terminalFactor r s * (if terminalClass s = z then 1 else 0)) := by
  cases hp : s.pending
  · have only : moves r r.last s s.center 1 0 = [terminalMove s 0 4] := by
      simp [moves,terminalMove,hp]
    simpa [closingValue,hp,only,terminalWeight] using
      terminalReward r s z 0 4 (fun _ => rfl)
  let a := if rebate r r.last s then 3 else 12
  let b := if rebate r r.last s then 1 else 3
  have m₀ : moves r r.last s s.center 1 0 = [terminalMove s 0 a] := by
    simp [moves,terminalMove,hp,a]
  have m₁ : moves r r.last s s.center 1 1 = [terminalMove s 0 b] := by
    simp [moves,terminalMove,hp,b]
  have m₂ : moves r r.last s s.center 1 2 = [terminalMove s 1 b] := by
    simp [moves,terminalMove,hp,b]
  have total : terminalWeight r s = a + (b+b) := by
    simp only [terminalWeight,hp,if_true,a,b]
    split <;> rfl
  have e (n) : s.pending = false → n = (0:ℕ) := by simp [hp]
  simp only [closingValue,hp,if_true,beq_self_eq_true,bne_self_eq_false,Bool.and_false,
    Bool.false_eq_true,if_false,show List.range 3 = [0,1,2] by rfl,List.map_cons,List.map_nil,
    m₀,m₁,m₂,List.sum_cons,List.sum_nil,add_zero,terminalReward r s z _ _ (e _),
    total,Nat.cast_add,add_mul]

#print axioms terminalPayout
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

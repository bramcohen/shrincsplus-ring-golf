import VerifierRingWalkCost

/-! Count every one-block call up to the owner-root packet.
The final alphabet digit is used only in the guard. It appears
once in the total, alongside the other 46 sibling digits. -/
namespace Alias29.U2752.Verifier.RingCost
open Uniform2752.Digest (Accepted)
open Forward (value rowCap)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 25000

theorem digits (u : Alphabet.Symbols) :
    ((List.range 47).map (RingDigits.digit u)).sum = 147 := by
  rw [← Alphabet.sum147 u]
  simp only [Alphabet.sumOf, Alphabet.digitSum, Nat.add_assoc]
  rfl

theorem split (a : Accepted) :
    ((List.range 46).map (value a)).sum + value a 46 = 147 := by
  have h : ((List.range (46+1)).map (value a)).sum = 147 :=
    digits (Alphabet.decode (RingDigits.rankOf a))
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton] at h
  exact h

theorem caps : ((List.range 45).map rowCap).sum = 339 := by decide +kernel

theorem blocks (a : Accepted) :
    1 + (value a 46 + 13) + RingWalk.blocks a 45 = 545 := by
  have := split a
  rw [RingWalk.blocks,caps]
  change 1 + (value a 46 + 13) + (((List.range 46).map (value a)).sum + 339 + 45) = 545
  omega

private theorem order_le (a : Accepted) (i : Nat) : RingWalk.order a i ≤ 15 := by
  unfold RingWalk.order
  split <;> decide

/-- Charge the single row-one nonce instruction in addition to the
fixed per-pair charge. Keep the two prices per hash lane separate. -/
theorem steps_le (a : Accepted) (i : Nat) :
    RingWalk.instructions a i ≤
      30*(i+1) + 25*((List.range (i+1)).map (value a)).sum +
      42*i + 27*((List.range i).map rowCap).sum + (if 1 < i then 1 else 0) := by
  induction i with
  | zero =>
    have := order_le a 0
    simp [RingWalk.instructions,RingWalk.siblingSteps]
    omega
  | succ i ih =>
    have ht := order_le a (i+1)
    rw [RingWalk.instructions, RingWalk.siblingSteps, RingWalk.pairSteps, RingPair.extra,
      List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    have caps_step :
        ((List.range (i+1)).map rowCap).sum = ((List.range i).map rowCap).sum + rowCap i := by
      rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    rw [caps_step]
    split_ifs at * <;> omega

theorem steps (a : Accepted) :
    RingWalk.instructions a 45 + 25 * value a 46 ≤ 16099 := by
  have h := steps_le a 45
  rw [caps, if_pos (by decide)] at h
  have split := split a
  change RingWalk.instructions a 45 ≤ 30*46 + 25*((List.range 46).map (value a)).sum +
    42*45 + 27*339 + 1 at h
  omega

/-- Pair and unary calls cost two more ordinary cycles than their
instruction counts. Include 130 cycles for each compression. -/
theorem price (a : Accepted) (bonus : Nat) (he : bonus ≤ 1) :
    let n := value a 46 + 13
    1010 + (27*n+bonus) + RingWalk.instructions a 45 ≤ 17505 ∧
    1010 + (159*n+bonus) + (RingWalk.instructions a 45 + 132*RingWalk.blocks a 45)
      ≤ 89313 := by
  have charge := steps a
  have calls := blocks a
  have h : value a 46 ≤ 22 := (Forward.guard_digits (Alphabet.decode (RingDigits.rankOf a))).2.2.1
  dsimp only
  constructor <;> omega

end Alias29.U2752.Verifier.RingCost

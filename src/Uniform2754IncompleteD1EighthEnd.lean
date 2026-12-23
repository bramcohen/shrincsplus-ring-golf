import Uniform2754IncompleteD1EighthCore
import Uniform2754IncompleteD1MiddleReward

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem eighthClass (q : ℕ) (s : State) (z : ℕ × ℕ) :
    (if terminalClass s = z then (1:ℚ) else 0) =
      drawFactor q s.count z.1 *
        (if z.1-s.count = 0 ∧ min z.1 (endLevel s) = z.2 then 1 else 0) := by
  obtain ⟨b,h⟩ := z
  change (if (s.count,min s.count (endLevel s)) = (b,h) then (1:ℚ) else 0) = _
  rcases lt_trichotomy s.count b with lo|eq|hi
  · simp [lo.ne,show b-s.count ≠ 0 by omega]
  · subst b
    simp [drawFactor]
  simp [hi.ne',drawFactor,hi.not_ge]

theorem eighthRate {r : Row} (hl : r.last = 8) (s : State) :
    maskRate 8 8 true s.center .old s.marks = rankPrice r.last true (finalMasks r s) := by
  rw [←rankOracleEq,rankOracle,finalMasks,hl,maskRateEq]
  rfl

theorem eighthEndEq {r : Row} (hl : r.last = 8) (z : ℕ × ℕ) :
    MiddleValue r z.1 34 84 (step rankPrice r r.last (payout z)) (eighthEnd r z) := by
  intro s size hi
  have init : r.start = 0 := by rw [Row.start,Row.block,hl]; decide
  have eq : s.reset r r.last = s := by rw [State.reset,if_neg (by omega)]
  rw [lastDiagonal _ _ _ _ eq size,terminalPayout,terminalFactor,eighthClass r.lanes s z,
    eighthEnd,eighthRate hl]
  have weight : (if s.pending then (if rebate r 8 s then 5 else 18) else 4) =
      terminalWeight r s := by rw [terminalWeight,hl]
  change (terminalWeight r s : ℚ) * (_ * _) = _ *
    ((if z.1-s.count = 0 ∧ min z.1 (endLevel s) = z.2 then
      (if s.pending then (if rebate r 8 s then 5 else 18) else 4) *
        rankPrice r.last true (finalMasks r s) * 2^(34-s.center) else 0 : ℕ) : ℚ)
  rw [weight]
  split
  · rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      show (84:ℕ) = (34-s.center)+(s.center+2+48) by omega,
      pow_add (2:ℚ) (34-s.center) (s.center+2+48)]
    field_simp
  simp

#print axioms eighthEndEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

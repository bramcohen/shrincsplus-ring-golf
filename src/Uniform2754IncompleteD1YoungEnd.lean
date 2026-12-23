import Uniform2754IncompleteD1YoungFactor
import Uniform2754IncompleteD1TerminalBill

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def youngBase (s : State) := {s with count := 0}

def classDraw (q c : ℕ) (z : ℕ × ℕ) :=
  if min z.1 1 = z.2 then drawFactor q c z.1 else 0

def youngEnd (r : Row) (s : State) (a : ℕ) :=
  if a = 0 then terminalWeight r s * rankOracle r.last true (finalMasks r s) *
    2^(32-s.center) else 0

theorem classEnd (q : ℕ) (s : State) (flags : s.flags = 8) (z : ℕ × ℕ) :
    (if terminalClass s = z then (1:ℚ) else 0) =
      classDraw q s.count z * (if z.1-s.count = 0 then 1 else 0) := by
  obtain ⟨b,h⟩ := z
  have e : terminalClass s = (s.count,min s.count 1) := by
    simp [terminalClass,flags,show Nat.testBit 8 3 = true by rfl,
      show Nat.testBit 8 2 = false by rfl,show Nat.testBit 8 1 = false by rfl]
  rw [e]
  rcases lt_trichotomy s.count b with lo|eq|hi
  · simp [lo.ne,show b-s.count ≠ 0 by omega]
  · subst b
    simp [classDraw,drawFactor]
  simp [hi.ne',classDraw,drawFactor,hi.not_ge]

theorem youngEndEq (r : Row) (s : State) (eq : s.reset r r.last = s)
    (size : s.marks.active.length ≤ s.center) (hi : s.center ≤ 32)
    (flags : s.flags = 8) (z : ℕ × ℕ) :
    step rankPrice r r.last (payout z) s =
      classDraw r.lanes s.count z / 2^82 * youngEnd r (youngBase s) (z.1-s.count) := by
  rw [lastDiagonal _ _ _ _ eq size,terminalPayout,terminalFactor,
    classEnd r.lanes s flags z,youngEnd,rankOracleEq]
  change (terminalWeight r s : ℚ) * (_ * _) = _ *
    ((if z.1-s.count = 0 then terminalWeight r s * rankPrice r.last true (finalMasks r s) *
      2^(32-s.center) else 0 : ℕ) : ℚ)
  by_cases h : z.1-s.count = 0
  · rw [if_pos h,if_pos h,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      show (82:ℕ) = (32-s.center)+(s.center+2+48) by omega,
      pow_add (2:ℚ) (32-s.center) (s.center+2+48)]
    field_simp
  simp [h]

#print axioms classEnd
#print axioms youngEndEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

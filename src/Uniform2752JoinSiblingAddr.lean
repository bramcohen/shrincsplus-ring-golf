import Uniform2752JoinFixedControl

/-! Physical frames for a draw and its partner. Both children share
a 128-byte block so XOR by 64 swaps their frame addresses. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base lists count count_le list_step list_span capacity seekPC)
open JoinPick (Control)
open Uniform2752.JoinLabel (divisor)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
open TopBatch (read w small)
open LowerFrames (modulus cap_pos)
open TopBatch.Next (Layout)
open JoinRecover (Child)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

def requestIndex (j a : Nat) := 2*j+a%2
def otherIndex (j a : Nat) := 2*j+(1-a%2)

theorem next_frame (j : Nat) :
    w (base (2*j))+64 = w (base (2*j+1)) := by
  rw [show w (base (2*j))+64 = w (base (2*j)+64) from bv_ofNat_add _ _]
  rw [show base (2*j)+64 = base (2*j+1) by unfold base;omega]

theorem xor_frame {j : Nat} (hi : 2*j+1 < 1984) (a : Nat) :
    w (base (requestIndex j a)) ^^^ 64 = w (base (otherIndex j a)) := by
  have even : w (base (2*j)) ^^^ 64 = w (base (2*j+1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor,small (by unfold base;omega),small (by unfold base;omega)]
    change base (2*j) ^^^ 64 = base (2*j+1)
    have low : (base (2*j) ^^^ 64) % 2^7 = 64 := by
      rw [Nat.xor_mod_two_pow,show base (2*j) % 2^7 = 0 by unfold base;omega]
      decide
    have high : (base (2*j) ^^^ 64) >>> 7 = base (2*j) >>> 7 := by
      rw [Nat.shiftRight_xor_distrib,show (64 : Nat) >>> 7 = 0 by decide,Nat.xor_zero]
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at high
    unfold base at *
    omega
  by_cases h : a%2 = 0
  · simpa only [requestIndex,otherIndex,h,Nat.add_zero,Nat.sub_zero] using even
  · have odd : a%2 = 1 := by omega
    simp only [requestIndex,otherIndex,odd,Nat.sub_self,Nat.add_zero,← even]
    rw [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

theorem pick_frames {s : MachineState} {j a : Nat}
    (kids : TopSeek.field s 16 = w (base (2*j))) (step : JoinLoop.fieldNat s 0 = a) :
    TopSeek.draw s = w (base (requestIndex j a)) ∧
    TopSeek.other s = w (base (otherIndex j a)) := by
  rw [(JoinPick.sides s).1,(JoinPick.sides s).2,step,kids,next_frame]
  by_cases h : a%2 = 0
  · simp [requestIndex,otherIndex,h]
  · have odd : a%2 = 1 := by omega
    simp [requestIndex,otherIndex,odd]

#print axioms pick_frames
#print axioms xor_frame
end
end Alias29.U2752.JoinSweep

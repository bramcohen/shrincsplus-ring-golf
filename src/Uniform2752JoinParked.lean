import Uniform2752JoinFixedControl

/-! A suspended list described by frame address, independent of x4.
Restoring x4 at seek recovers the two saved cursor fields and END. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base lists count count_le list_step list_span capacity seekPC)
open JoinPick (Prefix Linked test body partner)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinClean (Value)
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinState (Frame)
open JoinLoop (fieldNat)
open TopSeek (stateAddr)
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

structure Parked (s : MachineState) (x : Nat) (l r : Child) (m cap d k : Nat)
    (value : Body → Value) (out : List Pair) : Prop where
  cursor : Frame (test l r m) l.first.length r.first.length cap (read s (x+24)) (read s (x+28))
    (partner l r (read s (x+24))) out
  data : Linked s d k l r value (out.map (body l r))
  count : read s (x+4) = d+32*out.length

variable {s : MachineState} {x m cap d k : Nat} {l r : Child}
  {value : Body → Value} {out : List Pair}

theorem parked_iff (pos : (s.getReg .x4).toNat = x) (al : x%8 = 0) (lim : x+64 ≤ 2^24) :
    Parked s x l r m cap d k value out ↔ Prefix s l r m cap d k value out := by
  have addr : (stateAddr s).toNat = x+24 := by
    rw [stateAddr,BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat+24 < 2^64;omega),pos]
    rfl
  have a : read s (x+24) = fieldNat s 0 := by
    rw [← addr];exact JoinBand.low s _ (by omega)
  have b : read s (x+28) = fieldNat s 1 := by
    rw [show x+28 = (stateAddr s).toNat+4 by omega];exact JoinBand.high s _ (by omega)
  have e : read s (x+4) = (TopHash.slot s).toNat := by
    rw [← pos,JoinBand.high s _ (by omega),TopHash.slot,BitVec.zeroExtend,
      BitVec.toNat_setWidth_of_le (by decide)]
  constructor
  · intro h
    refine ⟨?_,h.data,e.symm.trans h.count⟩
    rw [JoinContinue.Stored,← a,← b]
    exact h.cursor
  · intro h
    refine ⟨?_,h.data,e.trans h.count⟩
    rw [a,b]
    exact h.cursor

theorem Parked.size (h : Parked s x l r m cap d k value out) : out.length ≤ cap := by
  have st := h.cursor
  unfold Frame at st
  split at st
  · exact st.fits
  · obtain ⟨_,_,_,_,inv⟩ := st
    exact inv.fits

#print axioms parked_iff
#print axioms Parked.size
end
end Alias29.U2752.JoinSweep

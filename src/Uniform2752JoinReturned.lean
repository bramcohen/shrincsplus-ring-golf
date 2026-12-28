import Uniform2752JoinFeed
import Uniform2752JoinTipOutput

/-! A child return includes the four frame fields consumed by its parent.
COMPLETE marks the first list, even when the replay has added slots. -/

namespace Alias29.U2752.JoinNode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small)
open TopBatch.Next (Layout)
open JoinAction (slots Located)
open JoinPick (Resident)
open JoinRecover (Child)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

local instance returnEq : DecidableEq Uniform2752.JoinPackets.Body := Classical.typeDecidableEq _

structure Returned (s : MachineState) (x d m : Nat) (c : Child) : Prop where
  produced : Produced s d m c
  start : read s x = c.start
  complete : read s (x+44) = c.start+32*c.first.length
  out : read s (x+48) = d
  used : read s (x+52) = d+4*c.batch.length
  aligned : c.start%8 = 0
  room : c.start+32*(slots c).length ≤ d

variable {s : MachineState} {x d m p k : Nat} {g : TopBatch.Next.Layout} {c : Child}

theorem Returned.located (h : Returned s x d m c)
    (lo : g.d+4*g.cap ≤ c.start) (hi : d ≤ 2^24) : Located g c :=
  ⟨by have := h.aligned;omega,lo,h.room.trans hi⟩

theorem Returned.resident (h : Returned s x d m c) (pre : Pre g p k s)
    (al : x%8 = 0) (afterFrame : g.f+64 ≤ x) (before : x+64 ≤ g.a)
    (lo : g.d+4*g.cap ≤ c.start) (hi : d ≤ 2^24) :
    Resident s g.a g.cap m (w x) c := by
  have := pre.space
  have := g.array.2
  have eq : (w x).toNat = x := small (by omega)
  have ax : (w x).toNat%8 = 0 := by rw [eq];exact al
  have lim : (w x).toNat+64 ≤ MEMORY_BYTES := by
    change (w x).toNat+64 ≤ 2^24
    omega
  refine ⟨⟨ax,lim⟩,?_,by omega,?_,?_,by omega,h.aligned,?_,h.produced.first⟩
  · rw [pre.frame,small (by omega)];omega
  · rw [TopSeek.first,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      ← JoinBand.low s _ ax,eq,h.start]
  · rw [← read_word s _ ax,eq,h.complete]
  · have size : c.first.length ≤ (slots c).length := by
      rw [slots,Uniform2752.JoinStore.cells,List.length_append]
      omega
    have := h.room
    omega

theorem Pre.childAddr (h : Pre g p k s) : TopSeek.field s 16 = w g.kids := by
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  have eq : (s.getReg .x4).toNat = g.f := by rw [h.frame,small (by omega)]
  have al : (s.getReg .x4).toNat%8 = 0 := by rw [eq];exact h.aligned.1
  apply BitVec.eq_of_toNat_eq
  rw [TopSeek.field,← read_word s _ al,eq,h.kids,small (by omega)]

#print axioms Returned.resident
#print axioms Pre.childAddr
end
end Alias29.U2752.JoinNode

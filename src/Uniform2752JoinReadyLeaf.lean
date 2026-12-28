import Uniform2752JoinLeafLayout

/-! From the batch-entry triple, nonce prefix and frame to actual leaf output. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap Uniform2752.JoinReplay
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore
open JoinNode (Node)
open Uniform2752.JoinClean (scan)
open JoinSweep (Saved Move buffer)
open LowerFrames (capacity)
open LowerFrames (seekPC)
open TopBatch (w read small)
open TopHash (start)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {s : MachineState} {n j : Nat} {l : Layer} {T : Tree} {f : Tree.Prepare} {q : Hash}

theorem from_snapshot {x : Word} {plan : JoinSweep.Plan} {initial : MachineState}
    (hl : T.layer = layer l) (shape : fits T.layer j (.leaf (capacity l j)) = true)
    (h : Node T f (JoinWrite.table q) j (.leaf (capacity l j)))
    (hi : j < LowerFrames.count l) (le : n ≤ capacity l j)
    (childEq : plan.child j = h.output (JoinSweep.start l j))
    (label : plan.label j = 1) (price : plan.charge j = (capacity l j-n)*blocks l)
    (lo : 2 ≤ j) (cut : LowerFrames.count l/2 ≤ j)
    (frame : Metadata initial l j n (T.producer j) x)
    (early : x.toNat+72 ≤ LowerFrames.base j)
    (triple : TripleAt initial x (firstBody f q j n))
    (data : JoinBand.Stored initial (JoinSweep.start l j) 1 ((scan T f).read (table q) j)
      (entries T f q j n)) :
    JoinSweep.CanFinish plan l q initial j := by
  refine can_finish (n := n) hl shape h cut hi le childEq label price ?_
  intro t cur
  have here := frame.move cur hi
  have focus : Focus t j := ⟨cur.frame,cur.root,cur.ports⟩
  obtain ⟨lay,buf⟩ := here.layout focus lo hi triple.span early
  obtain ⟨pos,first,count,ptr⟩ := here.pointers focus hi
  have len : (entries T f q j n).length = n := by rw [entries,List.length_map,List.length_range]
  obtain ⟨records,labels⟩ := restore data cur hi (by rw [len];exact le) pos
  rw [len] at labels
  have input := triple.move cur hi early
  rw [← ptr] at input
  refine ⟨⟨?_,cur.mode (by omega),lay,count,here.table focus cut hi lay buf,
    input.input ?_ here.tree,records⟩,labels,buf,first⟩
  · rw [cur.pc,JoinSweep.entry,if_neg (by omega)]
  · rw [TopHash.header,cur.frame,
      show w (LowerFrames.base j)+32 = w (LowerFrames.base j+32) from bv_ofNat_add _ _]
    exact here.header

#print axioms from_snapshot
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip

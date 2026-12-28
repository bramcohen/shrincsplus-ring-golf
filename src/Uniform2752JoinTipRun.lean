import Uniform2752JoinInnerUpdate
import Uniform2752JoinLeafOne

/-! Charge the exact layer-specific nonce cost, increment END, and
keep the same three input values for the next nonce. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (scan pack)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinPackets (header)
open Uniform2752.Trees (Shape)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open JoinNode (Node Match)
open JoinAction (slots)
open TopBatch.Next (Layout)
open TopBatch (w read)
open Tip.JoinTip (Metadata TripleAt firstBody entries table Focus)
open Signer.Scan.RingRows (Run)
open LowerFrames (seekPC)
open LowerFrames (count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {plan : Plan} {a : Layer} {q : Hash} {s t : MachineState}
  {T : Tree} {f : Tree.Prepare} {j n : Nat} {x : Word}

theorem tip_metadata {p : Uniform2752.JoinPackets.Producer} (hi : j < count a)
    (frame : Metadata s a j n p x) (reg : s.getReg .x4 = w (base j))
    (st : JoinPick.Stable s t (start a j) (capacity a j))
    (last : (TopHash.slot t).toNat = start a j+32*(n+1)) :
    Metadata t a j (n+1) p x := by
  have := count_le a
  have h := Patch.of_stable hi reg st
  have addr : (t.getReg .x4).toNat = base j := by
    rw [st.frame,reg,TopBatch.small (by unfold base;omega)]
  have al : (t.getReg .x4).toNat%8 = 0 := by rw [addr];unfold base;omega
  have endEq := JoinBand.high t _ al
  rw [addr] at endEq
  rw [TopHash.slot,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)] at last
  refine ⟨(first_same hi reg st.frame st.base).trans frame.first,endEq.trans last,?_,?_,?_,
    (h.label hi (j := j/2) (by omega)).trans frame.label,by rw [h.local_header hi,frame.header],
    ?_,?_,st.tree.trans frame.tree⟩
  all_goals rw [h.local_read hi (by decide) (by decide)]
  all_goals
    first
    | exact frame.limit
    | exact frame.kids
    | exact frame.parent
    | exact frame.ptr
    | exact frame.out

theorem tip_run (saved : AllSaved plan a q s T f) (hl : T.layer = Tip.JoinTip.layer a)
    (shape : fits T.layer j (.leaf (capacity a j)) = true)
    (h : Node T f (JoinWrite.table q) j (.leaf (capacity a j)))
    (lo : 2 ≤ j) (cut : count a/2 ≤ j) (hi : j < count a) (room : n < capacity a j)
    (childEq : plan.child j = h.output (start a j)) (label : plan.label j = 1)
    (price : plan.charge j = (capacity a j-n)*Tip.blocks a)
    (frame : Metadata s a j n (T.producer j) x)
    (triple : TripleAt s x (firstBody f q j n))
    (data : JoinBand.Stored s (start a j) 1 ((scan T f).read (table q) j) (entries T f q j n))
    (pc : s.pc = seekPC a) (cur : Focus s j) (mode : s.getReg .x7 = 0) :
    ∃ t, Run q s t (Tip.blocks a) ∧ t.pc = TopSeek.loc (seekPC a) 18 ∧
      JoinPick.Stable s t (start a j) (capacity a j) ∧
      Changed plan a q s t T f j (Tip.blocks a) 1 := by
  have early := (saved j lo hi).early cut
  rw [frame.ptr] at early
  have before : x.toNat+72 ≤ base j := by unfold base;omega
  obtain ⟨t,path,back,st,last,next⟩ :=
    Tip.JoinTip.leaf_one hl shape h lo cut hi room frame before triple data pc cur mode
  have patch := Patch.of_stable hi cur.frame st
  have newFrame := tip_metadata hi frame cur.frame st last
  have old := triple.band (patch.triples hi) (by decide) triple.span.lo early.2
  have fresh : TripleAt t x (firstBody f q j (n+1)) :=
    ⟨old.span,old.x0,old.x1,old.mask,old.a0,old.a1,old.b0,old.b1,old.c0,old.c1⟩
  have bill : plan.charge j = (capacity a j-(n+1))*Tip.blocks a + Tip.blocks a := by
    rw [price,show capacity a j-n = (capacity a j-(n+1))+1 by omega,Nat.add_mul,Nat.one_mul]
  have stage : Suspended (plan.debit j (Tip.blocks a)) a q t T f j := by
    refine ⟨.tip shape h room childEq label ?_ cut newFrame before fresh next,?_⟩
    · simp only [Plan.debit,if_true,bill,Nat.add_sub_cancel]
    · intro _
      rw [newFrame.ptr];exact early
  obtain ⟨allNext,eq,others⟩ := saved.update lo hi patch (by rw [bill];omega) stage
  refine ⟨t,path,back,st,patch,allNext,eq,?_,others⟩
  rw [delivered,delivered,frame.last,newFrame.last]
  omega

#print axioms tip_run
end
end Alias29.U2752.JoinSweep

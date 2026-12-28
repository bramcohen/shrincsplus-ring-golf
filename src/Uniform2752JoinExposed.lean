import Uniform2752JoinSnapshot
import Uniform2752JoinReturnRow
import Uniform2752JoinAvailable

/-! Recover the logical child prefix directly from the physical END.
Both the suspended join and the suspended nonce scan expose the same
read contract to their parent. -/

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
open JoinPick (body packets packets_eq)
open Uniform2752.JoinState (Frame)
open JoinRecover (Child)
open LowerFrames (count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

def delivered (s : MachineState) (a : Layer) (j : Nat) :=
  (read s (base j+4) - start a j)/32

structure Exposed (s : MachineState) (a : Layer) (j m : Nat) (c : Child) : Prop where
  first : read s (base j) = start a j
  parent : read s (base j+20) = base (j/2)
  slot : c.start = start a j
  size : delivered s a j ≤ c.first.length
  bound : c.first.length ≤ capacity a j
  data : JoinBand.Stored s c.start m c.value (c.first.take (delivered s a j))

variable {plan : Plan} {a : Layer} {q : Hash} {s : MachineState}
  {T : Tree} {f : Tree.Prepare} {j : Nat}

theorem Snapshot.expose (h : Snapshot plan a q s T f j) :
    Exposed s a j (plan.label j) (plan.child j) := by
  cases h with
  | @tip n x shape node le childEq label price cut frame early triple data =>
    rw [childEq,label]
    have num : delivered s a j = n := by unfold delivered;rw [frame.last];omega
    have e : (node.output (start a j)).first = Tip.JoinTip.entries T f q j (capacity a j) := by
      change ((scan T f).run (JoinWrite.table q) j (.leaf (capacity a j))).first = _
      rw [Uniform2752.JoinReplay.Rules.run]
      rfl
    refine ⟨frame.first,frame.parent,rfl,?_,?_,?_⟩
    · rw [num,e,Tip.JoinTip.entries,List.length_map,List.length_range];exact le
    · rw [e,Tip.JoinTip.entries,List.length_map,List.length_range]
    · rw [num,e,Tip.JoinTip.entries,← List.map_take,List.take_range,Nat.min_eq_left le]
      exact data
  | @inner g m n u v l r out h shape inside idx high childEq label price left lm right rm bounds tree fixed parked =>
    rw [childEq,label]
    have num : delivered s a j = out.length := by unfold delivered;rw [parked.count];omega
    have pre := Frame.prefix parked.cursor
    have eq : (h.node.output g.a).first =
        packets (h.node.left.output u) (h.node.right.output v) m (capacity a j) := by
      rw [← idx.cap];exact (h.first u v).symm
    have mapped : out.map (body (h.node.left.output u) (h.node.right.output v)) =
        (h.node.output g.a).first.take (delivered s a j) := by
      rw [num,eq,packets_eq,← List.map_take,← pre]
    have len := congrArg List.length mapped
    rw [List.length_map,List.length_take,num] at len
    refine ⟨fixed.first,fixed.parent,idx.slots,by rw [num];omega,?_,?_⟩
    · rw [eq,packets,List.length_take];omega
    · rw [← mapped]
      change JoinBand.Stored s g.a _ _ _
      rw [idx.slots]
      exact parked.data.stored

#print axioms Snapshot.expose
end
end Alias29.U2752.JoinSweep

import Uniform2752JoinFixedAfter

/-! Reinstall the suspended producer after the machine advances one
row or emits one new cell. The number of stores still required by the
batch decreases by the exact number of HASH calls just executed. -/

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
open LowerFrames (count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {plan : Plan} {a : Layer} {q : Hash} {s t : MachineState}
  {T : Tree} {f : Tree.Prepare} {j m n u v blocks : Nat} {g : TopBatch.Next.Layout}
  {l r : Shape} {out xs : List Pair}

structure Changed (plan : Plan) (a : Layer) (q : Hash) (s t : MachineState)
    (T : Tree) (f : Tree.Prepare) (j blocks added : Nat) : Prop where
  patch : Patch a j s t
  saved : AllSaved (plan.debit j blocks) a q t T f
  costEq : blocks + cost (plan.debit j blocks).charge (count a-2) =
    cost plan.charge (count a-2)
  length : delivered t a j = delivered s a j + added
  others : ∀ i, 2 ≤ i → i < count a → j ≠ i → delivered t a i = delivered s a i

theorem inner_update (allSaved : AllSaved plan a q s T f)
    (h : Match g T f (JoinWrite.table q) j m n l r)
    (shape : fits T.layer j (.join m n g.cap l r) = true)
    (inner : j < leaves T.layer)
    (idx : AtIndex a j g) (low : 2 ≤ j) (high : 2*j+1 < count a)
    (childEq : plan.child j = h.node.output g.a)
    (label : plan.label j = modulus a (j/2))
    (price : plan.charge j = (JoinAction.slots (h.node.output g.a)).length - out.length)
    (left : plan.child (2*j) = h.node.left.output u) (lm : plan.label (2*j) = m)
    (right : plan.child (2*j+1) = h.node.right.output v) (rm : plan.label (2*j+1) = m)
    (bounds : HT3.Loop.Bounds g (base (j/2)) (modulus a (j/2)))
    (tree : s.getMem 0x2008 = (T.producer j).tree)
    (fixed : Fixed s a j
      (w (Uniform2752.JoinPackets.header (T.producer j) (Uniform2752.JoinClean.pack 0 0))))
    (parked : Parked s (base j) (h.node.left.output u) (h.node.right.output v)
      m (capacity a j) (start a j) (modulus a (j/2))
      (h.node.output g.a).value out)

    (frame : s.getReg .x4 = w (base j)) (stable : JoinPick.Stable s t g.a g.cap)
    (next : Parked t (base j) (h.node.left.output u) (h.node.right.output v)
      m (capacity a j) (start a j) (modulus a (j/2)) (h.node.output g.a).value xs)
    (len : xs.length = out.length + blocks) :
    Changed plan a q s t T f j blocks blocks := by
  have hi : j < count a := by omega
  rw [idx.slots,idx.cap] at stable
  have patch := Patch.of_stable hi frame stable
  have pre := Uniform2752.JoinState.Frame.prefix next.cursor
  have lim := congrArg List.length pre
  rw [List.length_take] at lim
  have enough : xs.length ≤ (JoinAction.slots (h.node.output g.a)).length := by
    have sub (c : JoinRecover.Child) : c.first.length ≤ (JoinAction.slots c).length := by
      unfold JoinAction.slots Uniform2752.JoinStore.cells
      rw [List.length_append]
      omega
    apply Nat.le_trans _ (sub _)
    have eq : (h.node.output g.a).first =
        JoinPick.packets (h.node.left.output u) (h.node.right.output v) m (capacity a j) := by
      rw [← idx.cap];exact (h.first u v).symm
    rw [eq,JoinPick.packets_eq,List.length_map]
    omega
  have localState : Suspended (plan.debit j blocks) a q t T f j := by
    refine ⟨.inner h shape inner idx high childEq label ?_ left lm right rm bounds
      (stable.tree.trans tree) (fixed.after_row hi frame stable) next,by intro;omega⟩
    simp only [Plan.debit,if_true,price]
    omega
  obtain ⟨saved,eq,others⟩ := allSaved.update low hi patch (by omega) localState
  refine ⟨patch,saved,eq,?_,others⟩
  rw [delivered,delivered,next.count,parked.count]
  omega

#print axioms inner_update
end
end Alias29.U2752.JoinSweep

import Uniform2752JoinStill

/-! A local write preserves every other suspended producer. Only the
updated index may be repriced. The input triples lie below all frames. -/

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

structure Suspended (plan : Plan) (a : Layer) (q : Hash) (s : MachineState)
    (T : Tree) (f : Tree.Prepare) (j : Nat) : Prop where
  state : Snapshot plan a q s T f j
  early : count a/2 ≤ j → 0x80000 ≤ read s (base j+40) ∧ read s (base j+40)+72 ≤ 0x92000

variable {plan : Plan} {a : Layer} {q : Hash} {s t : MachineState}
  {T : Tree} {f : Tree.Prepare} {i j : Nat}

theorem Suspended.copy (h : Suspended plan a q s T f j) (change : FrameCopy a j s t)
    (triples : JoinBand.Band s t 0x80000 0x92000)
    (cells : JoinBand.Band s t (start a j) (start a j+32*capacity a j))
    (price : Nat → Nat) (eq : price j = plan.charge j) :
    Suspended {plan with charge := price} a q t T f j ∧ delivered t a j = delivered s a j := by
  have := count_le a
  have frm := change.same
  have hj := change.bound
  have space := room hj
  unfold buffer at space
  have extent : start a j+32*capacity a j ≤ 2^24 := by omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · cases h.state with
    | @tip n x shape node le childEq label cost cut frame early triple data =>
      have before := h.early cut
      rw [frame.ptr] at before
      have size : (Tip.JoinTip.entries T f q j n).length = n := by
        rw [Tip.JoinTip.entries,List.length_map,List.length_range]
      exact .tip shape node le childEq label (eq.trans cost) cut
        (change.metadata frame) early
        (triple.band triples (by decide) before.1 before.2)
        (cells.stored extent (start_align hj) (by rw [size];omega) data)
    | @inner g m n u v l r out model shape inside idx high childEq label cost left lm right rm bounds tree fixed parked =>
      exact .inner model shape inside idx high childEq label (eq.trans cost) left lm right rm
        bounds (change.tree.trans tree) (change.fixed fixed)
        (parked.move (by unfold base;omega) (by unfold base;omega) frm (start_align hj) extent cells)
  · rw [frm (base j+40) (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩]
    exact h.early
  · rw [delivered,delivered,frm (base j+4) (by omega) (by omega)
      ⟨by unfold base;omega,by unfold base;omega⟩]

theorem Suspended.preserve (h : Suspended plan a q s T f j) (change : Patch a i s t)
    (hi : i < count a) (hj : j < count a) (ne : i ≠ j)
    (price : Nat → Nat) (eq : price j = plan.charge j) :
    Suspended {plan with charge := price} a q t T f j ∧ delivered t a j = delivered s a j := by
  exact h.copy (change.copy hi hj ne)
    (fun z l r ok => change.triples hi z (by omega) r ok) (change.slots hi hj ne) price eq

#print axioms Suspended.copy
#print axioms Suspended.preserve
end
end Alias29.U2752.JoinSweep

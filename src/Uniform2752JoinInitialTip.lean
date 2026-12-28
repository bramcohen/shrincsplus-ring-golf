import Uniform2752JoinInitialInner
import Uniform2752JoinStartup

/-! From leaf triples and the tree word at resume, derive every
initial producer snapshot for the installed plan. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
open Uniform2752.JoinRows (layout)
open Uniform2752.JoinClean (NoTwins scan)
open Uniform2752.Trees (Shape)
open JoinNode (Node Match)
open JoinRecover (Child)
open Signer.Scan.Attached.Route.LowerCall
open TopBatch.Next (Layout)
open Uniform2752.JoinReplay (Rules Runs)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

variable {l : Layer} {s : MachineState} {j : Nat}
variable {T : Tree} {f : Tree.Prepare} {q : Hash}
variable {t : MachineState}

def LeafInputs (l : Layer) (q : Hash) (s : MachineState) (T : Tree) (f : Tree.Prepare) :=
  s.getMem 0xb2008 = T.tree ∧
  ∀ j, count l/2 ≤ j → j < count l →
    Tip.JoinTip.TripleAt s (tripleBase l j) (Tip.JoinTip.firstBody f q j 0)

theorem CleanHeap.initial_tip (h : CleanHeap l q T f)
    (ready : LowerFrames.Ready l s t) (inputs : LeafInputs l q s T f)
    (lo : 2 ≤ j) (hi : j < count l) {n : Nat} (eq : atShape l j = .leaf n) :
    Suspended h.plan l q t T f j := by
  have site := h.site (by omega) hi
  rw [eq] at site
  have sched := site.schedule
  rw [scheduled,decide_eq_true_eq] at sched
  obtain ⟨cut,rfl⟩ := sched
  have range := triple_range cut hi
  have data := (inputs.2 j cut hi).band (triple_mem ready) (by decide) range.1 range.2
  have frame := initial_metadata ready h.layerEq inputs.1 cut hi
  have early : (tripleBase l j).toNat+72 ≤ base j := by unfold base;omega
  refine ⟨.tip (n := 0) site.size (site.node lo) (Nat.zero_le _) (h.child_eq lo hi eq _)
    (by rw [h.label,leaf_mod cut hi]) ?_ cut frame early data ?_,?_⟩
  · change (if count l/2 ≤ j then capacity l j * Tip.blocks l else
        (JoinAction.slots (h.child j)).length) = _
    rw [if_pos cut];rfl
  · intro i lt
    exact absurd lt (Nat.not_lt_zero _)
  · intro _
    rw [frame.ptr]
    exact range

theorem CleanHeap.setup (h : CleanHeap l q T f) (inputs : LeafInputs l q s T f) :
    Setup h.plan l q s T f := by
  refine ⟨h.layerEq,rfl,rfl,?_⟩
  intro t ready j lo hi
  cases eq : atShape l j with
  | leaf n => exact h.initial_tip ready inputs lo hi eq
  | join m n c x y => exact h.initial_inner ready inputs.1 lo hi eq

#print axioms CleanHeap.initial_tip
#print axioms CleanHeap.setup
end
end Alias29.U2752.JoinSweep

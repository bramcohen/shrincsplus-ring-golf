import Uniform2752JoinSchedule
import Uniform2752JoinNode

/-! Propagate the clean-tree hypothesis to the logical producer at
each physical index. Only the nonroot nodes require unique lists. -/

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
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

variable {l : Layer} {s : MachineState} {j : Nat}
variable {T : Tree} {f : Tree.Prepare} {q : Hash}

structure CleanHeap (l : Layer) (q : Hash) (T : Tree) (f : Tree.Prepare) : Prop where
  layerEq : T.layer = layer l
  clean : NoTwins T f (JoinWrite.table q) 1 (Uniform2752.JoinRows.layout T.layer)

structure Site (l : Layer) (q : Hash) (T : Tree) (f : Tree.Prepare) (j : Nat) (x : Shape) : Prop where
  schedule : scheduled l j x = true
  size : fits T.layer j x = true
  clean : NoTwins T f (JoinWrite.table q) j x
  node : 2 ≤ j → Node T f (JoinWrite.table q) j x

theorem Site.children {m n c : Nat} {x y : Shape} (h : Site l q T f j (.join m n c x y)) :
    Site l q T f (2*j) x ∧ Site l q T f (2*j+1) y := by
  have sch := h.schedule
  have fit := h.size
  have clean := h.clean
  simp only [scheduled,Bool.and_eq_true] at sch
  simp only [fits,Bool.and_eq_true] at fit
  rw [NoTwins] at clean
  exact ⟨⟨sch.1.2,fit.1.2,clean.2.2.1,fun _ => ⟨clean.1.1,clean.1.2,clean.2.2.1⟩⟩,
    ⟨sch.2,fit.2,clean.2.2.2,fun _ => ⟨clean.2.1.1,clean.2.1.2,clean.2.2.2⟩⟩⟩

theorem CleanHeap.site (h : CleanHeap l q T f) (lo : 1 ≤ j) (hi : j < count l) :
    Site l q T f j (atShape l j) := by
  have even := layer_count l
  induction j using Nat.strong_induction_on with
  | h i ih =>
    by_cases root : i = 1
    · subst i
      rw [atShape,if_pos (by decide)]
      refine ⟨installed_schedule l,?_,?_,fun h => by omega⟩
      · rw [h.layerEq];exact installed_fits l
      · rw [← h.layerEq];exact h.clean
    have parent := ih (i/2) (by omega) (by omega) (by omega)
    cases eq : atShape l (i/2) with
    | leaf n =>
      have sch := parent.schedule
      rw [eq,scheduled,decide_eq_true_eq] at sch
      omega
    | join m n c x y =>
      rw [eq] at parent
      obtain ⟨left,right⟩ := parent.children
      obtain ⟨dx,py⟩ := at_children (by omega) eq
      rw [← dx] at left
      rw [← py] at right
      by_cases e : i%2 = 0
      · rwa [show 2*(i/2) = i by omega] at left
      · rwa [show 2*(i/2)+1 = i by omega] at right

#print axioms Site.children
#print axioms CleanHeap.site
end
end Alias29.U2752.JoinSweep

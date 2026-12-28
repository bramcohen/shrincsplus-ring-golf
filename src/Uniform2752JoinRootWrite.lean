import Uniform2752JoinRequests
import Uniform2752JoinRootRow

/-! The root stores only STEP and CUR. A completed row and a parked
row have the same draw count, so both preserve the child bounds. -/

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
open JoinLoop (fieldNat)
open Signer.Scan.RingRows (Run)
open TopSeek (loc field)
open LowerFrames (seekPC count_le count base capacity modulus list_span)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {plan : Plan} {a : Layer} {q : Hash} {s t : MachineState}
  {T : Tree} {f : Tree.Prepare} {j cycles : Nat}

theorem root_write (saved : AllSaved plan a q s T f) (cov : Covered s a)
    (hi : 1 < count a) (frame : s.getReg .x4 = w (base 1))
    (path : Steps Signer.image s cycles cycles t)
    {step cur : Nat} (upd : JoinLoop.Updated s t step cur)
    (seen : Seen s a 1 (step + if cur = 0 then 0 else 1)) :
    Travel a q T f 1 plan plan s t 0 ∧ stepAt t 1 = step ∧ cursorAt t 1 = cur ∧
      read t (base 1+16) = read s (base 1+16) := by
  have st : JoinPick.Stable s t (start a 1) (capacity a 1) :=
    (JoinPick.of_update upd (by rw [frame];decide) (by rw [frame];exact heap_span (by decide))).1
  have patch := Patch.of_stable hi frame st
  obtain ⟨pos,off⟩ := frame_cursor hi (upd.frame.trans frame)
  rw [upd.step] at pos
  rw [upd.cur] at off
  have lo : 0xc0000 ≤ start a 1 := (list_span hi.le).1
  have endPos := end_eq hi
  have bound := (list_span (j := 1+1) hi).2.1
  change start a (1+1) ≤ 0xfcf000 at bound
  unfold buffer at endPos
  have same (j : Nat) (l : 2 ≤ j) (b : j < count a) :=
    (saved j l b).preserve patch hi b (by omega) plan.charge rfl
  have grows (j : Nat) (l : 2 ≤ j) (b : j < count a) :
      delivered s a j ≤ delivered t a j := (same j l b).2.symm.le
  refine ⟨⟨.steps path,st.regs,?_,?_,st.tree,fun j l b => (same j l b).1,?_,rfl,rfl,
    Nat.zero_add _,grows⟩,pos,off,?_⟩
  · intro z v ok
    apply patch.keep z v
    all_goals (try unfold base) <;> omega
  · intro z l b v
    exact patch.keep z v (.inr l) (.inl b) (.inl (by unfold base at b;omega))
  · intro j l b
    have active : Seen s a j (drawsAt t j) := by
      by_cases e : 1 = j
      · subst j;rw [drawsAt,pos,off];exact seen
      · rw [patch.draws hi (by omega) e];exact cov j l b
    exact ⟨active.1.trans (grows _ (by omega) (by omega)),active.2.trans (grows _ (by omega) b)⟩
  · exact patch.keep _ (by constructor <;> decide) (.inr (by decide))
      (.inr (.inl (by decide))) (.inl (by unfold base;omega))

#print axioms root_write
end
end Alias29.U2752.JoinSweep

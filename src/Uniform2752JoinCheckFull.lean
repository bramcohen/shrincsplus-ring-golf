import Uniform2752JoinAsk

/-! The seek branch compares END and LIMIT before distinguishing
leaves from joins. At capacity it goes to full even if CUR is live. -/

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
open LowerFrames (seekPC count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {plan : Plan} {a : Layer} {q : Hash} {s t : MachineState}
  {T : Tree} {f : Tree.Prepare} {j cycles : Nat}

theorem AtSeek.nonroot (h : AtSeek s a j) (mode : ModeZero a s)
    (lo : 2 ≤ j) (hi : j < count a) : TopSeek.root s = false := by
  have := count_le a
  apply beq_eq_false_iff_ne.mpr
  intro eq
  have pos : (s.getReg .x4).toNat = base j := by rw [h.2,TopBatch.small (by unfold base;omega)]
  rw [eq,mode.root] at pos
  change 0x92040 = base j at pos
  unfold base at pos
  omega

theorem at_capacity (h : Snapshot plan a q s T f j) (hi : j < count a)
    (pc : AtSeek s a j) : TopSeek.full s = true ↔ delivered s a j = capacity a j := by
  have := count_le a
  have len : read s (base j+4) = start a j+32*delivered s a j ∧
      read s (base j+8) = start a j+32*capacity a j := by
    cases h with
    | tip _ _ _ _ _ _ _ frame _ _ _ =>
      exact ⟨by rw [delivered,frame.last];omega,frame.limit⟩
    | inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ fixed parked =>
      exact ⟨by rw [delivered,parked.count];omega,fixed.limit⟩
  have le := h.expose.size.trans h.expose.bound
  rw [TopSeek.full,BitVec.ult,heap_field pc.2 (by omega),heap_field pc.2 (by omega),
    len.1,len.2,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

theorem full_once (saved : AllSaved plan a q s T f) (cov : Covered s a)
    (mode : ModeZero a s) (lo : 2 ≤ j) (hi : j < count a)
    (pc : AtSeek s a j) (full : TopSeek.full s = true) : Once a q T f j plan s := by
  have := count_le a
  obtain ⟨t,path,here,_,keep⟩ := (LowerFrames.site a).seek pc.1
    (by rw [pc.2];exact heap_span (by omega))
  rw [LowerSeek.seekPC,pc.nonroot mode lo hi,if_neg (by decide),if_pos full] at here
  exact ⟨plan,t,0,Travel.quiet saved cov path keep,.inl (.inl here)⟩

#print axioms at_capacity
#print axioms full_once
end
end Alias29.U2752.JoinSweep

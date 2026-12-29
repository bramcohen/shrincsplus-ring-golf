import Top2752ScanTipEnd

/-! Carry the installed output pointers and last frame through the keygen
first pass. The picked branch keeps its existing contract. A retry reaches
the first recovery seek with both subtrees represented in the final state. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr capacity)
set_option autoImplicit false

variable {s t : MachineState} {i j off : Nat} {T : Leaves} {x : Half}

/-- OUT, USED and STOP before the first batch at this frame. -/
def OutputStart (s : MachineState) (i : Nat) : Prop :=
  half s (frameAt i 48) 0 = outAt i ∧ half s (frameAt i 48) 1 = outAt i ∧
    half s (frameAt i 56) 0 = outAt i + 4 * capacity i

def PendingOutputs (s : MachineState) (k : Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ k → OutputStart s i

theorem OutputStart.copy (h : OutputStart s i)
    (first : t.getMem (frameAt i 48) = s.getMem (frameAt i 48))
    (last : t.getMem (frameAt i 56) = s.getMem (frameAt i 56)) : OutputStart t i := by
  simp only [OutputStart, half, first, last]
  exact h

private theorem output_ne (hi : i < 824) (hj : j < 824) (ho : off = 48 ∨ off = 56) :
    frameAt i off ≠ frameAt j 24 := by
  intro e
  have eq := congrArg BitVec.toNat e
  rw [frame_nat hi (by omega), frame_nat hj (by decide)] at eq
  omega

/-- A first-pass visit can change the start/end and step/cursor words
of a frame, but neither word containing the output fields. -/
theorem output_untouched {S : Shape} (wf : Wf S) (hi : i < 824) (ho : off = 48 ∨ off = 56) :
    ¬ Touch S (frameAt i off) := by
  have loc := frame_nat hi (show off < 64 by omega)
  rintro (⟨-, b⟩ | ⟨j, node, area⟩)
  · omega
  have hj := (wf_nodes S wf j node).2
  rcases area with e | e | ⟨low, -⟩
  · have eq := congrArg BitVec.toNat e
    rw [loc, addr_nat' hj] at eq
    omega
  · exact output_ne hi hj ho e
  have := lists_lo' hj
  omega

def retrySeek (ls : List Leaf) (s : MachineState) : Prop :=
  seekAt ls s ∧ s.getReg .x28 = addr 823 ∧ ∀ i, 1 ≤ i → i < 824 → OutputStart s i

structure RetryAt (T : Leaves) (x : Half) (t : MachineState) : Prop where
  pass : passAt T (.retry x) t
  pc : t.pc = TopCombine.loc 0x1148 141
  frame : t.getReg .x4 = addr 823
  mode : t.getReg .x7 = 1
  last : t.getReg .x28 = addr 823
  env : Env t T 823
  pending : PendingOutputs t 823
  left : Rep t rootShapes.1 x.l
  right : Rep t rootShapes.2 x.r
  twins : t.getReg .x26 = twinWord (x.l.twins || x.r.twins)

theorem RetryAt.saved (h : RetryAt T x t) : TopCall.Saved t 0x1020 := h.pass.2

def retryPass (T : Leaves) : Outcome → MachineState → Prop
  | .picked a c, t => passAt T (.picked a c) t
  | .retry x, t => RetryAt T x t

/-- Use the actual first-pass start for x28 and the output fields.
The intermediate context has x7 = 0. Only the mode-independent facts
move to the final recovery state, whose x7 is now 1. -/
theorem RootOut.retryAt (ro : RootOut 0x1148 T s t (.retry x))
    (sv : TopCall.Saved s 0x1020) (last : s.getReg .x28 = addr 823)
    (outs : ∀ i, 1 ≤ i → i < 824 → OutputStart s i) : RetryAt T x t := by
  have pass : passAt T (.retry x) t := ⟨⟨s, ro⟩, saved_out sv ro⟩
  obtain ⟨pc, mode, u, ctx, regs, mem, left, right, twins, frame, keep, same⟩ := ro
  have lastU := (regs .x28 (by decide)).trans last
  have ready (i : Nat) (lo : 1 ≤ i) (hi : i < 824) : OutputStart u i := by
    have held (off : Nat) (ho : off = 48 ∨ off = 56) :=
      mem (frameAt i off) (output_untouched root_kids.wl hi ho)
        (output_untouched root_kids.wr hi ho) (output_ne hi (by decide) ho)
    exact (outs i lo hi).copy (held 48 (.inl rfl)) (held 56 (.inr rfl))
  have before := ctx.env fun i lo hi => (ready i lo hi).1
  exact ⟨pass, pc.trans (seek_pc _), frame.trans lastU, mode,
    (keep .x28 (by decide)).trans lastU,
    before.keep le_rfl (RegsPreserved.ports keep (by decide))
      (fun p _ _ => same p) (fun _ _ _ _ _ _ => same _) ((same _).trans ctx.tree),
    fun i lo hi => (ready i lo (by omega)).copy (same _) (same _),
    Rep.congr _ _ (fun p _ => same p) left, Rep.congr _ _ (fun p _ => same p) right,
    (keep .x26 (by decide)).trans twins⟩

/-- The first field for the stronger seek and retry predicates.
The existing fuel and cost bounds are unchanged. -/
theorem first_retry_field (ls : List Leaf) (s : MachineState) (h : retrySeek ls s) :
    SimRun Keygen.Image2752.image s (firstPass (triples ls)) rootBound (fun t o c =>
      c.blocks ≤ rootBound ∧ c.cycles ≤ 130 * c.blocks + 4 * rootBound ∧
        retryPass (triples ls) o t) := by
  obtain ⟨seek, last, outs⟩ := h
  refine (first_run HT3.Matched.keygen TopCall.keygen (triples ls) seek.1).conseq le_rfl ?_
  rintro t o c ⟨ro, fair⟩ steps
  refine ⟨by have := fair.2; omega, by have := fair.1; omega, ?_⟩
  cases o with
  | picked a c => exact ⟨⟨s, ro⟩, saved_out seek.2 ro⟩
  | retry x => exact ro.retryAt seek.2 last outs

#print axioms OutputStart.copy
#print axioms output_untouched
#print axioms RetryAt.saved
#print axioms RootOut.retryAt
#print axioms first_retry_field
end Alias29.U2752.Top.Mem

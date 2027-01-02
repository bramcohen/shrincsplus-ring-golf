import SignLogA5SimClose2752
import Top2752InitialSeek
import Top2752ScanRetry
import HT3Coeff2752

/-! Signer specialization of the Top2752 scan. See SignLogA5FullPass2752.md. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false
open SignerLog.HT3Clear (restricted restrict_code)
open SignerLog.HT3Walk (liveCall liveBlocks)
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

def sign_seekAt (ls : List Leaf) (z : MachineState) : Prop :=
  At (TopCombine.loc 0x5808 141) (triples ls) 1 rootShapes.1 rootShapes.2 false z
    ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩ ∧ TopCall.Saved z 0x1010

def sign_passAt (T : Leaves) (o : Outcome) (w : MachineState) : Prop :=
  (∃ s, RootOut 0x5808 T s w o) ∧ TopCall.Saved w 0x1010

theorem sign_saved_out {T : Leaves} {s t : MachineState} {o : Outcome} (sv : TopCall.Saved s 0x1010)
    (h : RootOut 0x5808 T s t o) : TopCall.Saved t 0x1010 := by
  have wl := root_kids.wl
  have wr := root_kids.wr
  cases o with
  | picked a c =>
    obtain ⟨-, regs, mem, -⟩ := h
    exact ⟨(regs .x3 (by decide)).trans sv.ctrl,
      (mem _ (ctrl_touch wl) (ctrl_touch wr) ctrl_frame).trans sv.link⟩
  | retry x =>
    obtain ⟨-, -, u, -, regs, mem, -, -, -, -, keep, same⟩ := h
    exact ⟨((keep .x3 (by decide)).trans (regs .x3 (by decide))).trans sv.ctrl,
      ((same _).trans (mem _ (ctrl_touch wl) (ctrl_touch wr) ctrl_frame)).trans sv.link⟩

variable {s t : MachineState} {i j off : Nat} {T : Leaves} {x : Half}
private theorem sign_output_ne (hi : i < 824) (hj : j < 824) (ho : off = 48 ∨ off = 56) :
    frameAt i off ≠ frameAt j 24 := by
  intro e
  have eq := congrArg BitVec.toNat e
  rw [frame_nat hi (by omega), frame_nat hj (by decide)] at eq
  omega
def sign_retrySeek (ls : List Leaf) (s : MachineState) : Prop :=
  sign_seekAt ls s ∧ s.getReg .x28 = addr 823 ∧ ∀ i, 1 ≤ i → i < 824 → OutputStart s i

structure SignRetryAt (T : Leaves) (x : Half) (t : MachineState) : Prop where
  pass : sign_passAt T (.retry x) t
  pc : t.pc = TopCombine.loc 0x5808 141
  frame : t.getReg .x4 = addr 823
  mode : t.getReg .x7 = 1
  last : t.getReg .x28 = addr 823
  env : Env t T 823
  pending : PendingOutputs t 823
  left : Rep t rootShapes.1 x.l
  right : Rep t rootShapes.2 x.r
  twins : t.getReg .x26 = twinWord (x.l.twins || x.r.twins)

theorem SignRetryAt.saved (h : SignRetryAt T x t) : TopCall.Saved t 0x1010 := h.pass.2

def sign_retryPass (T : Leaves) : Outcome → MachineState → Prop
  | .picked a c, t => sign_passAt T (.picked a c) t
  | .retry x, t => SignRetryAt T x t

/-- Use the actual first-pass start for x28 and the output fields.
The intermediate context has x7 = 0. Only the mode-independent facts
move to the final recovery state, whose x7 is now 1. -/
theorem RootOut.sign_retryAt (ro : RootOut 0x5808 T s t (.retry x))
    (sv : TopCall.Saved s 0x1010) (last : s.getReg .x28 = addr 823)
    (outs : ∀ i, 1 ≤ i → i < 824 → OutputStart s i) : SignRetryAt T x t := by
  have pass : sign_passAt T (.retry x) t := ⟨⟨s, ro⟩, sign_saved_out sv ro⟩
  obtain ⟨pc, mode, u, ctx, regs, mem, left, right, twins, frame, keep, same⟩ := ro
  have lastU := (regs .x28 (by decide)).trans last
  have ready (i : Nat) (lo : 1 ≤ i) (hi : i < 824) : OutputStart u i := by
    have held (off : Nat) (ho : off = 48 ∨ off = 56) :=
      mem (frameAt i off) (output_untouched root_kids.wl hi ho)
        (output_untouched root_kids.wr hi ho) (sign_output_ne hi (by decide) ho)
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
theorem sign_first_retry_field (ls : List Leaf) (s : MachineState) (h : sign_retrySeek ls s) :
    SimRun restricted s (firstPass (triples ls)) rootBound (fun t o c =>
      c.blocks ≤ rootBound ∧ c.cycles ≤ 130 * c.blocks + 4 * rootBound ∧
        sign_retryPass (triples ls) o t) := by
  obtain ⟨seek, last, outs⟩ := h
  refine (first_run liveBlocks liveCall (triples ls) seek.1).conseq le_rfl ?_
  rintro t o c ⟨ro, fair⟩ steps
  refine ⟨by have := fair.2; omega, by have := fair.1; omega, ?_⟩
  cases o with
  | picked a c => exact ⟨⟨s, ro⟩, sign_saved_out seek.2 ro⟩
  | retry x => exact ro.sign_retryAt seek.2 last outs

#print axioms sign_saved_out
#print axioms SignRetryAt.saved
#print axioms RootOut.sign_retryAt
#print axioms sign_first_retry_field
end Alias29.U2752.Top.Mem

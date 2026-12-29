import SignLogSaltParse2752
import SignGateTarget
import SignGateBranch

/-!
The target calculation and the first two branches of the redesigned scan. The parser's
registers and the two digest-local memory premises suffice. A match at 0x1360 still has
to pass the bitmap and failure-log checks. A miss at 0x1364 leads to the counter increment.
-/

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.U2752.SignerLog.Cap (Ready)
open Alias29.U2752.Signer.Scan (Frame reply parsed TargetReads targetLookup
  targetCode target_run_at)
open Alias29.U2752.SignLoop.Counter (TPrefix)
open Uniform2752.Digest (Mark pick)
open Uniform2752.Refresh
open DigestGate (ticks)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local irreducible] seed SaltWire.index

variable {entry s t : MachineState} {a : BitVec 256} {mark : Mark}

/-- The aligned word containing the one lookup lies beyond the scan's reply buffer. -/
private theorem lookup_above (v : Word) : 4192 ≤ (alignToDword (targetLookup v)).toNat := by
  have high : 4200 ≤ (targetLookup v).toNat := by
    rw [targetLookup, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change 4200 ≤ (v.toNat % 5265 * 4 % 2^64 + 16736256) % 2^64
    omega
  rw [alignToDword_toNat]
  omega

/-- Transport just the registers and the two conditional reads, from before the HASH. -/
theorem target_reads_frame (frame : Frame s t) (setup : TargetReads s mark a) :
    TargetReads t mark a := by
  have keep (p : Word) (hp : 4192 ≤ p.toNat) : t.getMem p = s.getMem p :=
    frame.mem p ⟨by rintro rfl; exact absurd hp (by decide),
      by rintro rfl; exact absurd hp (by decide), .inr hp⟩
  refine ⟨(frame.regs _ (by decide)).trans setup.state,
    (frame.regs _ (by decide)).trans setup.lut, (frame.regs _ (by decide)).trans setup.period,
    (frame.regs _ (by decide)).trans setup.radix, (frame.regs _ (by decide)).trans setup.stride,
    (frame.regs _ (by decide)).trans setup.offset, (frame.regs _ (by decide)).trans setup.first,
    (frame.regs _ (by decide)).trans setup.second, ?_, ?_⟩
  · intro good
    unfold MachineState.getWord32
    rw [keep _ (lookup_above _)]
    exact setup.lookup good
  · intro good x
    rw [keep _ (by split <;> decide)]
    exact setup.token good

/-- The first branch split precedes any exclusion by the history. -/
structure PickExit (s : MachineState) (mark : Mark) (a : BitVec 256) (t : MachineState) : Prop where
  pc : t.pc = if (pick mark a).isSome then 0x1360 else 0x1364
  frame : Frame s t
  memory : ∀ p, t.getMem p = (reply s a).getMem p
  buffer : readBuffer t 4160 32 = a

theorem PickExit.miss (exit : PickExit s mark a t) :
    t.pc = 0x1364 ↔ pick mark a = none := by
  rw [exit.pc]
  cases pick mark a <;> simp

theorem PickExit.matched (exit : PickExit s mark a t) :
    t.pc = 0x1360 ↔ ∃ p, pick mark a = some p := by
  rw [exit.pc]
  cases pick mark a <;> simp

/-- The 23 target instructions followed by one or two comparisons. -/
theorem parsed_target (scan : ParsedScan s a t) (setup : TargetReads s mark a) :
    ∃ u, Steps image t (23 + ticks a) (35 + ticks a) u ∧ PickExit s mark a u := by
  have code : CodeAt image 0x12fc targetCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  obtain ⟨u, run, pc, aim, regs, mem⟩ :=
    target_run_at code scan.pc scan.digest (target_reads_frame scan.frame setup)
  have test : CodeAt image u.pc DigestGate.test := by
    rw [pc]
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have cmp := DigestGate.dispatch test scan.digest (regs _ (by decide)) (regs _ (by decide)) aim
  rw [pc] at cmp
  refine ⟨_, run.trans cmp, ?_, (scan.frame.target regs mem).setPC _,
    fun p => (mem p).trans (scan.memory p), ?_⟩
  · change DigestGate.nextPC 0x1358 mark a = _
    unfold DigestGate.nextPC
    split <;> rfl
  · apply (Pack.read_iff _ 4160 4 a (by decide) (by decide)).mpr
    intro i hi
    rw [MachineState.getMem_setPC, mem]
    exact (Pack.read_iff _ 4160 4 a (by decide) (by decide)).mp scan.buffer i hi

/-- Both refreshes read the same one digest and leave the comparisons at the same state. -/
theorem target_comparison {D : Finset Query} {x : Env D (2^25)} {o : Fresh D}
    {keep : BitVec 256 → Set D} {locked : Set D} {n : ℕ} {h : Hash}
    (ready : Ready entry (extend D ∅ x.1) (2^25 - (n+1)) s)
    (read : Visible entry n (refresh keep n x o) h)
    (fixed : Kept locked (seed entry)) (safe : locked ⊆ keep o.1)
    (hn : n < 2^25) (setup : TargetReads s mark o.1) :
    let q := SaltWire.index entry (extend D ∅ x.1) (2^25 - (n+1))
    let u := prefixHash entry n (refresh (fun _ => locked) n x o)
    ∃ t, TPrefix image h (Eq t) s [q] 1 (101 + ticks o.1) ∧
      TPrefix image u (Eq t) s [q] 1 (101 + ticks o.1) ∧ PickExit s mark o.1 t := by
  obtain ⟨pre, full, scan⟩ := parse_comparison ready read fixed safe hn
  obtain ⟨t, steps, exit⟩ := parsed_target scan setup
  rw [show 101 + ticks o.1 = 66 + (35 + ticks o.1) by omega]
  exact ⟨t, pre.append_steps steps, full.append_steps steps, exit⟩

#print axioms target_reads_frame
#print axioms PickExit.miss
#print axioms PickExit.matched
#print axioms parsed_target
#print axioms target_comparison
end
end Alias29.U2752.SignerLog.Scan

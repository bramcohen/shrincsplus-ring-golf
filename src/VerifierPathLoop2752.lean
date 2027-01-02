import VerifierPathLoopRecords
import VerificationStages

/-! Run the 36 path descriptors on the selected row and branch on the
remaining quotient. The PC 6192 conditions are supplied by the caller. -/
namespace Alias29.U2752.Verifier.PathLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FirstDivide Descriptors
open Combine (slot)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 25000

variable {s t : MachineState} {k : Fin 4} {sig : Bytes 2752} {m : Nat}

/-- Preconditions at the end of the fixed-field loop. The index m is
the offset of the top active limb in units of 32-bit words. -/
structure Entry (s : MachineState) (k : Fin 4) (sig : Bytes 2752) (m : Nat) : Prop where
  pc : s.pc = 6192
  desc : s.getReg .x12 = slot descriptors 143
  profile : s.getMem 4392 = BitVec.ofNat 64 k.val
  tables : Tables s
  buf : readBuffer s 80 2752 = sig
  active : Active s m (sig.toNat / 256^2549 / Wire.highStart (Wire.layout k) 144)

/-- Dispatch and execute all 36 iterations, stopping at the x26 test. -/
theorem run (e : Entry s k sig m) :
    ∃ t, Steps image s (8 + steps k sig m 36) (11 + cost k sig m 36) t ∧
      Prefix s t k sig 36 (index k sig m 36) := by
  obtain ⟨u, setup, a⟩ := dispatch (k := k) e.pc e.desc e.profile
  have cursor : Cursor u k sig 0 m :=
    ⟨a.pc, a.descriptor, a.out, a.limit, a.active e.active, a.tables e.tables,
     (frame_buffer (fun p _ => a.mem p)).trans e.buf⟩
  obtain ⟨t, loop, p⟩ := cursor.iterate 36 le_rfl
  exact ⟨t, setup.trans loop, p.toCursor,
    fun w hw ho => (p.frame w hw ho).trans (a.mem w), p.records, p.zero⟩

/-- All 36 output records and the rest of the memory at ring entry. -/
structure Complete (z t : MachineState) (k : Fin 4) (sig : Bytes 2752) (m : Nat) : Prop where
  pc : t.pc = 6496
  code : CodeAt image t.pc ring
  desc : t.getReg .x12 = slot (pathBase k) 36
  out : t.getReg .x13 = slot 0x5000 36
  lim : t.getReg .x14 = slot 0x5000 36
  active : Active t m 0
  zero : t.getReg .x26 = 0
  tables : Tables t
  buf : readBuffer t 80 2752 = sig
  frame : Frame z t 0 36
  records : ∀ i : Fin 36, Written t k sig i

theorem Entry.advance (e : Entry s k sig m) (ok : Wire.unpack k sig ≠ none) :
    ∃ t, Steps image s (8 + steps k sig m 36 + 1) (11 + cost k sig m 36 + 1) t ∧
      Complete s t k sig (index k sig m 36) := by
  obtain ⟨u, loop, p⟩ := run e
  have small := (canonical k sig).mpr ok
  have zero := (p.zero (by decide)).mpr small
  have branch := PathDivide.test (s := u) p.pc
  rw [if_pos zero] at branch
  have active := p.active
  rw [small] at active
  have same : DivideLoop.WEq (u.setPC 6496) u := fun _ _ => rfl
  refine ⟨_, loop.trans branch, rfl, PathDivide.ring_at, p.desc, p.out, p.lim,
    ⟨active.bound, active.low, active.high, active.above,
      (value_eq same (Nat.succ_le_succ active.bound)).trans active.amount⟩, zero,
    p.tables.keep (fun _ _ _ => rfl), p.buf, p.frame, ?_⟩
  intro i
  have r := p.records i i.isLt
  exact ⟨r.record, r.modulus⟩

/-- Every successful wire parse supplies all 36 fields and moduli to
the ring code, including the owner at slot zero. -/
theorem Complete.fields (p : Complete s t k sig m) {parsed : Wire.Sig2752 k}
    (ok : Wire.unpack k sig = some parsed) (i : Fin 36) :
    Combine.record t (slot 0x5000 i.val) = (Wire.fields parsed).getD (144+i.val) 0 ∧
      t.getMem (slot 0x5000 i.val + 24) = BitVec.ofNat 64 (Wire.pathMod k i) := by
  refine ⟨(p.records i).record.trans ?_, (p.records i).modulus⟩
  rw [← (Wire.unpack_eq_some_iff k sig parsed).mp ok, decoded_pack]

theorem Prefix.range (p : Prefix s t k sig 36 m) :
    t.getReg .x26 = 0 ↔ Wire.unpack k sig ≠ none :=
  (p.zero (by decide)).trans (canonical k sig)

/-- The failure path preserves the memory and the loop results at PC
6480. Only x5 and x10 can change on the way to HALT. -/
theorem Entry.denied (e : Entry s k sig m) (bad : Wire.unpack k sig = none) :
    ∃ u t, Steps image s (8 + steps k sig m 36) (11 + cost k sig m 36) u ∧
      Prefix s u k sig 36 (index k sig m 36) ∧ PathDivide.Rejected u t := by
  obtain ⟨u, loop, p⟩ := run e
  obtain ⟨t, denied⟩ := PathDivide.stop (s := u) p.pc (fun h => p.range.mp h bad)
  exact ⟨u, t, loop, p, denied⟩

/-- Invalid high parts reach the rejecting ECALL even at exact fuel. -/
theorem Entry.reject (e : Entry s k sig m) (bad : Wire.unpack k sig = none) :
    ∃ t, t.pc = 6492 ∧ t.getReg .x10 = 1 ∧
      ∀ fuel, Riscv.execute image (fuel + (8 + steps k sig m 36 + 4)) s =
        pure ⟨.failure, t, 11 + cost k sig m 36 + 4, 0⟩ := by
  obtain ⟨_, t, loop, _, denied⟩ := e.denied bad
  refine ⟨t, denied.pc, denied.status, ?_⟩
  intro fuel
  rw [show fuel + (8 + steps k sig m 36 + 4) = fuel + 4 + (8 + steps k sig m 36)
        by omega, loop.execute, denied.execute, map_pure]
  rfl

/-- Dispatch costs 11 cycles, the loop at most 29084, and the final
test costs 1 cycle on success or 4 through the rejecting HALT. -/
theorem Entry.segment (e : Entry s k sig m) :
    Segment image (fun t => Wire.unpack k sig ≠ none ∧ Complete s t k sig (index k sig m 36))
      s 0 29099 := by
  have bound := total k sig m e.active.bound
  by_cases ok : Wire.unpack k sig ≠ none
  · obtain ⟨t, path, c⟩ := e.advance ok
    exact .weaken (.steps path (.next ⟨ok, c⟩)) le_rfl (by omega)
  · obtain ⟨_, _, loop, _, denied⟩ := e.denied (not_not.mp ok)
    exact .weaken (.steps loop (.steps denied.steps (.stop denied.halt (by rw [denied.mode]; rfl))))
      le_rfl (by omega)

end Alias29.U2752.Verifier.PathLoop

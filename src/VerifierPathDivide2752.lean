import VerifierPathDivideWire
import VerificationStages

/-! From the last path division to the rejecting HALT or the first
ring instruction. The check is equivalent to the wire decoder's
range check given the dividend after all earlier high digits. -/
namespace Alias29.U2752.Verifier.PathDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FirstDivide
set_option autoImplicit false

variable {s : MachineState} {k : Fin 4} {m x : Nat} {b : Bytes 2752}

/-- The continuing branch skips two ADDIs and the ECALL. -/
theorem Entry.advance (e : Entry s k m x) (ok : x < 33536) :
    ∃ t, Steps image s (instructions m 0 + 29) (cycles m 0 + 29) t ∧
      t.pc = 6496 ∧ Stored s t x := by
  obtain ⟨u, steps, pc, stored⟩ := e.last
  have pass := test pc
  rw [if_pos (stored.zero.mpr ok)] at pass
  rw [Nat.div_eq_of_lt ok] at steps
  exact ⟨_, steps.trans pass, rfl, stored.move 6496⟩

/-- A nonzero leftover quotient fails even when only the exact number
of instructions to HALT is available. -/
theorem Entry.reject (e : Entry s k m x) (large : 33536 ≤ x) :
    ∃ t, t.pc = 6492 ∧ t.getReg .x10 = 1 ∧
      ∀ fuel, Riscv.execute image (fuel + (instructions m (x/33536) + 32)) s =
        pure ⟨.failure, t, cycles m (x/33536) + 32, 0⟩ := by
  obtain ⟨u, steps, pc, stored⟩ := e.last
  obtain ⟨t, denied⟩ := stop pc (mt stored.zero.mp (not_lt.mpr large))
  refine ⟨t, denied.pc, denied.status, ?_⟩
  intro fuel
  rw [show fuel + (instructions m (x/33536) + 32) =
    fuel + 4 + (instructions m (x/33536) + 28) by omega, steps.execute,
    denied.execute, map_pure]
  rfl

theorem Entry.invalid (e : Entry s k m (incoming k b)) (bad : Wire.unpack k b = none) :
    let q := incoming k b / 33536
    ∃ t, t.pc = 6492 ∧ t.getReg .x10 = 1 ∧
      ∀ fuel, Riscv.execute image (fuel + (instructions m q + 32)) s =
        pure ⟨.failure, t, cycles m q + 32, 0⟩ :=
  e.reject ((out_of_range k b).mp bad)

/-- For a packed signature the last record contains field 179.
The ring starts with the computed modulus in the record's fourth word. -/
theorem Entry.packed (sig : Wire.Sig2752 k) (e : Entry s k m (incoming k (Wire.pack sig)))
    (input : readBuffer s 80 2752 = Wire.pack sig) :
    ∃ t, Steps image s (instructions m 0 + 29) (cycles m 0 + 29) t ∧
      t.pc = 6496 ∧ CodeAt image t.pc ring ∧ Stored s t (incoming k (Wire.pack sig)) ∧
      Combine.record t (Combine.slot 0x5000 35) = (Wire.fields sig).getD 179 0 := by
  have small : incoming k (Wire.pack sig) < 33536 := by
    rw [← not_le, ← out_of_range, Wire.unpack_pack]
    exact Option.some_ne_none _
  obtain ⟨t, steps, pc, record⟩ := e.advance small
  exact ⟨t, steps, pc, pc.symm ▸ ring_at, record, record.packed sig input⟩

/-- In the longest path the division costs 773 cycles and 32 more
cover the aligned extraction, reconstruction, branch and rejecting exit. -/
theorem Entry.segment (e : Entry s k m x) :
    Segment image (fun t => t.pc = 6496 ∧ x < 33536 ∧ Stored s t x) s 0 805 := by
  have cost (q : Nat) : cycles m q ≤ 773 := by
    have bound := e.active.bound
    unfold cycles trimCost
    split_ifs <;> omega
  by_cases ok : x < 33536
  · obtain ⟨t, steps, pc, stored⟩ := e.advance ok
    exact .weaken (.steps steps (.next ⟨pc, ok, stored⟩)) le_rfl (by have := cost 0; omega)
  · obtain ⟨u, steps, pc, stored⟩ := e.last
    obtain ⟨_, denied⟩ := stop pc (mt stored.zero.mp ok)
    exact .weaken (.steps steps (.steps denied.steps (.stop denied.halt (by rw [denied.mode]; rfl))))
      le_rfl (by have := cost (x/33536); omega)

end Alias29.U2752.Verifier.PathDivide

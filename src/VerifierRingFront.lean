import VerifierRingPath

/-! The first three halfwords come from the high part of the 50-bit
limb. Save the two four-digit groups and keep the guard group in x7.
The metadata stores are unchanged from the old 51-instruction prefix. -/
namespace Alias29.U2752.Verifier.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Fields
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1600000

abbrev Writes := Mem → ℕ → ℕ → Mem
def applyWrites (z : MachineState) (f : Writes) (m : Mem) :=
  f m (front z).toNat (mid z)

/-- Evaluate the remaining stores on the current memory. As each group
is stored, this value stays fixed. The reference memory after the first
metadata stores is used only for its words, never for a lookup address. -/
def expected (z : MachineState) := applyWrites z seq1 (st0 4728 z).mem

structure Cut (z s : MachineState) (i c : ℕ) (f : Writes) (a d : ℕ) : Prop
    extends Path z s i c where
  symbol : Images.Fields.loaded s a d
  rest : applyWrites z f s.mem = expected z

variable {z s : MachineState}

theorem halfMem (r : Result) (s : MachineState) (b : Bool) :
    (takeHalf r s b).mem = (r.toState s).mem := rfl

private theorem start (q : Path z z 0 0) :
    ∃ s, Cut z s 52 61 seq1 Alphabet.top ((front z).toNat%255) ∧
      s.getReg .x6 = 255#64 ∧ s.getReg .x17 = 16670720#64 ∧
      (s.getReg .x15).toNat = (front z).toNat/255 := by
  have step := q.next first false 16670720#64 255#64 (front z) q.tables.top
    (by decide) rfl trivial rfl rfl rfl rfl (mem0 4728 z) rfl
  have eq : (takeHalf first.res z).mem = (st0 4728 z).mem := by
    rw [halfMem]; rfl
  have pending : applyWrites z seq1 (takeHalf first.res z).mem = expected z :=
    congrArg (applyWrites z seq1) eq
  exact ⟨_, ⟨step.1, step.2, pending⟩, rfl, rfl, rfl⟩

private theorem secondHalf (q : Cut z s 52 61 seq1 Alphabet.top ((front z).toNat%255))
    (w : s.getReg .x6 = 255#64) (b : s.getReg .x17 = 16670720#64)
    (v : (s.getReg .x15).toNat = (front z).toNat/255) :
    ∃ t, Cut z t 68 83 seq2 Alphabet.second ((front z).toNat/255%255) ∧
      t.getReg .x6 = 255#64 ∧ (t.getReg .x15).toNat = (front z).toNat/255/255 := by
  have ok : second.res.obligs s := by
    simp only [Result.obligs, second.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, q.base]
    decide
  have pt : (second.res.toState s).getReg .x7 =
      (rv64_remu (s.getReg .x15) (s.getReg .x6) <<< (1 : Nat)) + s.getReg .x17 := rfl
  rw [w, b] at pt
  have step := q.toPath.next second true 16670720#64 255#64 (s.getReg .x15)
    q.tables.second (by decide) rfl ok rfl rfl q.base rfl (mem1 4728 s q.base) pt
  have eq := store1 4728 s q.base q.symbol
  refine ⟨_, ⟨step.1, step.2.cast (by rw [v]; rfl), ?_⟩, w, ?_⟩
  · exact (congrArg (applyWrites z seq2) eq).trans q.rest
  · change (rv64_divu (s.getReg .x15) (s.getReg .x6)).toNat = _
    rw [w, ←v]
    rfl

theorem frontRun (p : Path z z 0 0) :
    ∃ t, Cut z t 85 103 seq3 Alphabet.guard ((front z).toNat/255/255%255) := by
  obtain ⟨_, a, w, b, v⟩ := start p
  obtain ⟨s, q, h6, h15⟩ := secondHalf a w b v
  have ok : guard.res.obligs s := by
    simp only [Result.obligs, guard.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, q.base]
    decide
  have pt : (guard.res.toState s).getReg .x7 =
      (rv64_remu (s.getReg .x15) (s.getReg .x6) <<< (1 : Nat)) + 16678680#64 := rfl
  rw [h6] at pt
  have step := q.toPath.next guard false 16678680#64 255#64 (s.getReg .x15)
    q.tables.guard (by decide) rfl ok rfl rfl q.base rfl (mem2 4728 s q.base) pt
  have eq : (takeHalf guard.res s).mem =
      write s.mem 1 Alphabet.second ((front z).toNat/255%255) := by
    rw [halfMem]; exact store2 4728 s q.base q.symbol
  have h : applyWrites z seq3 (takeHalf guard.res s).mem = expected z := by
    rw [eq]
    exact q.rest
  exact ⟨_, step.1, step.2.cast (by rw [h15]; rfl), h⟩

end Alias29.U2752.Verifier.RingDigits

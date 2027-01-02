import VerifierPathLoopStep

/-! Preserve every completed path record as the code advances.
The prefix invariant also retains the input and selected descriptor row. -/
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

variable {s t z : MachineState} {k : Fin 4} {sig : Bytes 2752} {i m : Nat}

theorem Written.keep {a : Fin 36} (old : Written s k sig a) (h : Frame s t i (i+1))
    (earlier : a.val < i) : Written t k sig a := by
  have saved (off : Word) (le : off.toNat ≤ 24) :
      t.getMem (slot 0x5000 a.val + off) = s.getMem (slot 0x5000 a.val + off) := by
    have hi : (slot 0x5000 a.val + off).toNat = 0x5000 + 32*a.val + off.toNat := by
      rw [BitVec.toNat_add, slot_nat (by omega), Nat.mod_eq_of_lt (by omega)]
    exact h _ (.inl (by omega)) (.inl (by omega))
  have start := saved 0 (by decide)
  rw [add_zero] at start
  constructor
  · rw [Combine.record, start, saved 8 (by decide), saved 16 (by decide)]
    exact old.record
  · exact (saved 24 (by decide)).trans old.modulus

structure Prefix (z s : MachineState) (k : Fin 4) (sig : Bytes 2752) (i m : Nat) : Prop
    extends Cursor s k sig i m where
  frame : Frame z s 0 i
  records : ∀ a : Fin 36, a.val < i → Written s k sig a
  zero : 0 < i → (s.getReg .x26 = 0 ↔ high k sig i = 0)

theorem Prefix.next (p : Prefix z s k sig i m) (hi : i < 36) :
    let q := high k sig (i+1)
    ∃ t, Steps image s (instructions m q + tail i) (cycles m q + tail i) t ∧
      Prefix z t k sig (i+1) (nextIndex m q) := by
  obtain ⟨t, run, cursor, current, zero, keep⟩ := p.toCursor.step (a := ⟨i, hi⟩)
  change Frame s t i (i+1) at keep
  refine ⟨t, run, cursor, ?_, ?_, fun _ => zero⟩
  · intro w hw out
    exact (keep w hw (by omega)).trans (p.frame w hw (by omega))
  · intro a ha
    by_cases eq : a.val = i
    · have same : a = ⟨i, hi⟩ := Fin.ext eq
      exact same.symm ▸ current
    · exact (p.records a (by omega)).keep keep (by omega)

/-- Exact instruction and ordinary-cycle counts for any number of
completed slots between the dispatch and the final x26 test. -/
theorem Cursor.iterate (p : Cursor s k sig 0 m) (n : Nat) (hn : n ≤ 36) :
    ∃ t, Steps image s (steps k sig m n) (cost k sig m n) t ∧
      Prefix s t k sig n (index k sig m n) := by
  induction n with
  | zero =>
    exact ⟨s, .refl _, p, fun _ _ _ => rfl, fun _ h => by omega, fun h => by omega⟩
  | succ n ih =>
    obtain ⟨u, before, pfx⟩ := ih (by omega)
    obtain ⟨t, last, result⟩ := pfx.next (by omega)
    exact ⟨t, before.trans last, result⟩

end Alias29.U2752.Verifier.PathLoop

import SignLogHT3BatchTipInsert2752

/-!
The finished frames of the second pass (docs/reduction/SignLogHT3WalkReturnPlan2752.md,
"Descent design"). A finished frame `j` has COMPLETE at `+44`, its output list written from
OUT and USED at `+52` one word past the last output; every output is a record of its complete
prefix.

* `Done q s j n` : the finished facts at `j`, `n` complete records, about the reference `q`;
  the output points at records below `2·cap j` (a join's combine extends past COMPLETE).
* `doneRegion q j x` : the 32-bit words those facts read.
* `Done.transport` : a state agreeing on the region keeps the facts.
* `read_of_word` : `read` depends only on the aligned word it reads from.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {q s t : MachineState}

structure Done (q s : MachineState) (j n : Nat) : Prop where
  complete : TopBatch.read s ((frame j).toNat + 44) = listStart q j + 32 * n
  out : ∃ ys : List Nat, ys.length ≤ cap j ∧
    TopBatch.read s ((frame j).toNat + 52) = outStart q j + 4 * ys.length ∧
    TopBatch.Output s (outStart q j) ys ∧ ∀ p ∈ ys, ∃ i, i < 2 * cap j ∧ p = listStart q j + 32 * i

def doneRegion (q : MachineState) (j x : Nat) : Prop :=
  x = (frame j).toNat + 44 ∨ x = (frame j).toNat + 52 ∨
    ∃ i, i < cap j ∧ x = outStart q j + 4 * i

theorem Output.transport {d : Nat} {ys : List Nat} (h : TopBatch.Output s d ys)
    (agree : ∀ i, i < ys.length → TopBatch.read t (d + 4*i) = TopBatch.read s (d + 4*i)) :
    TopBatch.Output t d ys := by
  induction ys generalizing d with
  | nil => trivial
  | cons p rest ih =>
    obtain ⟨hd, tl⟩ := h
    refine ⟨?_, ih tl fun i hi => ?_⟩
    · have := agree 0 (by simp); simpa using this.trans hd
    · have := agree (i+1) (by simp; omega)
      rw [show d + 4 * (i+1) = d + 4 + 4 * i by ring] at this; exact this

theorem Done.transport {j n : Nat} (h : Done q s j n)
    (agree : ∀ x, doneRegion q j x → TopBatch.read t x = TopBatch.read s x) : Done q t j n := by
  obtain ⟨ys, len, used, data, slots⟩ := h.out
  refine ⟨(agree _ (.inl rfl)).trans h.complete, ys, len,
    (agree _ (.inr (.inl rfl))).trans used,
    Output.transport data fun i hi => agree _ (.inr (.inr ⟨i, by omega, rfl⟩)), slots⟩

theorem read_of_word {n : Nat} (h : t.getMem (alignToDword (TopBatch.w n)) =
    s.getMem (alignToDword (TopBatch.w n))) : TopBatch.read t n = TopBatch.read s n := by
  unfold TopBatch.read MachineState.getWord32; rw [h]

theorem align_nat {n : Nat} (hn : n < 2^64) :
    (alignToDword (TopBatch.w n)).toNat = n - n % 8 := by
  rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

#print axioms Done.transport
#print axioms read_of_word

end Alias29.U2752.SignerLog.HT3Walk

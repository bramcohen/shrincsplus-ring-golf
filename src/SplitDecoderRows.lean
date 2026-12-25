import RankFrontDraw
import DigitCallerPair

/-! §3.4. Read every digit descriptor and its referenced suffix row
from RankFront.data. The windows for both halves protect all 21 or 22
output digits, including during the second call. -/

namespace Alias29.U2752.SplitDecoder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.Rank.WordScan
open Uniform2753.CountScreen (Digits)
open SuffixBank DigitCaller
open RankFront (bank output desc start)
set_option autoImplicit false
attribute [local irreducible] build Rank.words

variable {l : Fin 4} {r : Bool} {d n p k : Nat} {w : Digits n}
    {s : MachineState}

/-- At depth d the next pointer is for d+1, with the empty row at
the end. This includes the jump from row 23 to 21 at HT3. -/
private def stream (s : MachineState) (l : Fin 4) (r : Bool) (d p : Nat) (w : Digits n) :=
  ∀ i : Fin n,
    s.getMem (BitVec.ofNat 64 (p + 16*i.val)) =
      BitVec.ofNat 64 (addr bank (slot l r (d+i.val+1))) ∧
    (s.getMem (BitVec.ofNat 64 (p + 16*i.val + 8))).toNat = w i

private theorem rows (present : Present s bank tables) (ref : Ref l r d w)
    (safe : output+8*k ≤ bank) (space : Region output k p (16*n))
    (ps : stream s l r d p w) : Rows s output k p w := by
  induction n generalizing p d with
  | zero => exact .nil
  | succ n ih =>
    have row := present.atRef ref.tail
    have before : output+8*k ≤ addr bank (slot l r (d+1)) := by unfold addr; omega
    obtain ⟨da, db, sep⟩ := space
    refine .cons ⟨da, by omega, by omega⟩ ⟨row.aligned, row.fits, .inr before⟩
      (ps 0).1 (ps 0).2 row.word (ih ref.tail ⟨by omega, by omega, by omega⟩ ?_)
    intro i
    have h := ps i.succ
    rw [Fin.val_succ, show p + 16*(i.val+1) = p+16+16*i.val by omega,
        show d+(i.val+1) = d+1+i.val by omega] at h
    exact h

theorem separated : ∀ l : Fin 4, output+8*(first l+second l) ≤ start ∧
    Region output (first l+second l) (desc l) (16 * first l) ∧
    Region output (first l+second l) (desc l+16*first l) (16 * second l) := by
  intro l
  obtain ⟨_,a,b,_⟩ := shape l
  unfold output desc start
  constructor
  · omega
  refine ⟨⟨by omega, ?_, .inr (by omega)⟩, ⟨by omega, ?_, .inr (by omega)⟩⟩
  all_goals unfold MEMORY_BYTES; omega

theorem both (h : RankFront.Loaded s) (l : Fin 4) :
    Rows s output (first l+second l) (desc l) (Rank.left (widths l)) ∧
    Rows s output (first l+second l) (desc l+16*first l) (Rank.right (widths l)) := by
  obtain ⟨bound,a,b⟩ := separated l
  have safe := bound.trans (by decide : start ≤ bank)
  refine ⟨rows h.present (left l) safe a ?_, rows h.present (right l) safe b ?_⟩
  · intro i
    rw [Nat.zero_add]
    exact h.left l i
  · intro i
    rw [Nat.zero_add]
    exact h.right l i

#print axioms separated
#print axioms both
end Alias29.U2752.SplitDecoder

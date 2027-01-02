import VerifierDescriptorRead

/-! Read the four control rows used by the shared HT verifier loop.
Each row is 33 words followed by one padding word. -/
namespace Alias29.U2752.Verifier.LayerDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen (newNX newCT)
open Uniform2752.CountScreen.Draw (reciprocal)
open Uniform2753.CountScreen.Rates (hits)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def row (l : Fin 4) := BitVec.ofNat 64 (rows + 272*l.val)
def shift (l : Fin 4) := [9,19,28,37].getD l.val 0

def Rows (s : MachineState) : Prop :=
  ∀ (l : Fin 4) (i : Fin 34), s.getMem (row l + BitVec.ofNat 64 (8*i.val)) =
    BitVec.ofNat 64 ((control l ++ [0]).getD i.val 0)

variable {s t : MachineState}

private theorem width : ∀ l : Fin 4, (control l ++ [0]).length = 34 := by decide +kernel

private theorem rowAt (h : Images.At s rows rowData) (l : Fin 4) :
    Images.At s (rows + 272*l.val) (words (control l ++ [0])) := by
  let f (i : Fin 4) := words (control i ++ [0])
  have len (i : Fin 4) : (f i).length = 272 := by unfold f; rw [words_size, width]
  change Images.At s rows (f 0 ++ (f 1 ++ (f 2 ++ (f 3 ++ [])))) at h
  simp only [List.append_nil, ← List.append_assoc] at h
  obtain rfl|rfl|rfl|rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by revert l; decide
  · exact h.left.left.left
  · have q := h.left.left.right
    rw [len] at q
    exact q
  · have q := h.left.right
    rw [List.length_append, len, len] at q
    exact q
  · have q := h.right
    rw [List.length_append, List.length_append, len, len, len] at q
    exact q

theorem initial (kg sg : Image) (input : ShrincsGolf.Input size .verify) :
    Rows (initialState (submission kg sg image) .verify input) := by
  have src : Images.At (initialState (submission kg sg image) .verify input)
      (dataBase image) data :=
    (loaded (kg := kg) (sg := sg) (vf := image) .verify input valid.1).data
  rw [facts.2] at src
  have h : Images.At (initialState (submission kg sg image) .verify input)
      (base + routines.length) rowData := src.left.left.left.left.right
  rw [before_size.1] at h
  intro l i
  rw [row, ← BitVec.ofNat_add]
  exact Descriptors.word_read (rowAt h l) (by rw [width]; exact i.isLt)
    (by unfold rows base; omega) (by rw [width]; unfold rows base; omega)

theorem Rows.keep (d : Rows s) (same : ∀ p : Word, rows ≤ p.toNat →
    p.toNat < descriptors → t.getMem p = s.getMem p) : Rows t := by
  intro l i
  rw [← d l i]
  have bounds : ∀ (l : Fin 4) (i : Fin 34),
      rows ≤ (row l + BitVec.ofNat 64 (8*i.val)).toNat ∧
      (row l + BitVec.ofNat 64 (8*i.val)).toNat < descriptors := by decide +kernel
  exact same _ (bounds l i).1 (bounds l i).2

theorem Rows.constants (d : Rows s) (l : Fin 4) :
    DrawResidual.words (s.getMem (row l)) (s.getMem (row l + 8)) = newNX l.val ∧
    s.getMem (row l + 16) = reciprocal l.val ∧
    s.getMem (row l + 24) = BitVec.ofNat 64 (hits * newCT l.val) ∧
    s.getMem (row l + 72) = BitVec.ofNat 64 (shift l) := by
  have a := d l 0
  rw [show BitVec.ofNat 64 (8*(0 : Fin 34).val) = 0#64 by rfl, BitVec.add_zero] at a
  rw [a]
  have b : s.getMem (row l + 8) = _ := d l 1
  have c : s.getMem (row l + 16) = _ := d l 2
  have e : s.getMem (row l + 24) = _ := d l 3
  have f : s.getMem (row l + 72) = _ := d l 9
  rw [b,c,e,f]
  clear a b c e f
  revert l
  decide +kernel

end Alias29.U2752.Verifier.LayerDraw

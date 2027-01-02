import VerifierDescriptorRead
import VerifierPathGroups

/-! The two control-row loads used at the start of Verifier.tree.
Read the little-endian words from the loaded image data. -/
namespace Alias29.U2752.Verifier.PathBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {s t : MachineState} {l : Fin 4}

structure Row (s : MachineState) (l : Fin 4) : Prop where
  cut : s.getMem (Order.row l.val + 64) = BitVec.ofNat 64 (cutoff l)
  bound : s.getMem (Order.row l.val + 88) = BitVec.ofNat 64 (limit l)

private theorem size_row : ∀ l : Fin 4, (control l ++ [0]).length = 34 := by
  decide +kernel

private theorem loaded_row (src : Images.At s base data) (l : Fin 4) :
    Images.At s (rows + 272*l.val) (words (control l ++ [0])) := by
  have h : Images.At s (base + routines.length) rowData := src.left.left.left.left.right
  rw [before_size.1] at h
  change Images.At s rows (words (control 0 ++ [0]) ++ (words (control 1 ++ [0]) ++
    (words (control 2 ++ [0]) ++ (words (control 3 ++ [0]) ++ [])))) at h
  have a := h.right
  rw [words_size, size_row] at a
  have b := a.right
  rw [words_size, size_row] at b
  have c := b.right
  rw [words_size, size_row] at c
  fin_cases l
  exacts [h.left, a.left, b.left, c.left]

theorem read_row (src : Images.At s base data) (l : Fin 4) : Row s l := by
  have read (i : ℕ) (hi : i < 13) :
      s.getMem (Order.row l.val + BitVec.ofNat 64 (8*i)) =
        BitVec.ofNat 64 ((control l).getD i 0) := by
    have h := Descriptors.word_read (i := i) (loaded_row src l)
      (by rw [size_row]; omega) (by unfold rows base; omega)
      (by rw [size_row]; unfold rows base; omega)
    have len := size_row l
    rw [List.length_append, List.length_singleton] at len
    rw [Order.row, ← BitVec.ofNat_add, h, List.getD_eq_getElem _ _ (by rw [size_row]; omega),
      List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact ⟨read 8 (by decide), read 11 (by decide)⟩

theorem initial (kg sg : Image) (input : ShrincsGolf.Input size .verify) (l : Fin 4) :
    Row (initialState (submission kg sg image) .verify input) l := by
  have src : Images.At (initialState (submission kg sg image) .verify input)
      (dataBase image) data :=
    (loaded (kg := kg) (sg := sg) (vf := image) .verify input valid.1).data
  rw [facts.2] at src
  exact read_row src l

theorem row_addresses : ∀ l : Fin 4,
    let x := Order.row l.val + 64
    let y := Order.row l.val + 88
    (rows ≤ x.toNat ∧ x.toNat < rows + 1088) ∧
    (rows ≤ y.toNat ∧ y.toNat < rows + 1088) ∧
    accessValid x 8 = true ∧ accessValid y 8 = true := by decide +kernel

theorem Row.keep (r : Row s l)
    (mem : ∀ w : Word, rows ≤ w.toNat → w.toNat < rows + 1088 → t.getMem w = s.getMem w) :
    Row t l := by
  obtain ⟨⟨lo,hi⟩, ⟨a,b⟩, _⟩ := row_addresses l
  exact ⟨(mem _ lo hi).trans r.cut, (mem _ a b).trans r.bound⟩

end Alias29.U2752.Verifier.PathBudget

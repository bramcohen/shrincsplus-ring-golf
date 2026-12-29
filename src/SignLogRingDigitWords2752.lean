import Alias29FieldCollect
import SignStoreRingRecord

/-! The two writes to each full digit word replace all eight bytes.
The final word is written in reverse order and retains its high byte.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Fields (merge4)
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem full_word (u v x y : Word) (i : ℕ) (hi : i < 64) :
    (merge4 (merge4 u x 0 false) y 4 false).getLsbD i =
    (merge4 (merge4 v x 0 false) y 4 false).getLsbD i := by
  have cleared : ∀ j : Fin 64,
      (~~~(255#64 <<< (0*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (1*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (2*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (3*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (4*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (5*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (6*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (7*8 : ℕ))).getLsbD j.val = false := by decide +kernel
  simp only [merge4, Bool.false_eq_true, ↓reduceIte, replaceByte,
    BitVec.getLsbD_or, BitVec.getLsbD_and]
  rcases cleared ⟨i,hi⟩ with h|h|h|h|h|h|h|h <;> simp only [h,Bool.and_false]
#print axioms full_word

theorem last_word (u v x y : Word) (i : ℕ) (hi : i < 56) :
    (merge4 (merge4 u y 4 true) x 0 false).getLsbD i =
    (merge4 (merge4 v y 4 true) x 0 false).getLsbD i := by
  have cleared : ∀ j : Fin 56,
      (~~~(255#64 <<< (0*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (1*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (2*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (3*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (4*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (5*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (6*8 : ℕ))).getLsbD j.val = false := by decide +kernel
  simp only [merge4, Bool.false_eq_true, ↓reduceIte, replaceByte,
    BitVec.getLsbD_or, BitVec.getLsbD_and]
  rcases cleared ⟨i,hi⟩ with h|h|h|h|h|h|h <;> simp only [h,Bool.and_false]
#print axioms last_word
end Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits

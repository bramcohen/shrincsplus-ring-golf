import SignStoreRingLoop
import SignMenuParameters2752
namespace Alias29.U2752.Signer.Scan.Stores.RingMeta
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure SameInputs (s t : MachineState) : Prop where
  packedPos : t.getMem 4320 = s.getMem 4320
  bitsWord : t.getMem 4360 = s.getMem 4360
  row : t.getMem 4368 = s.getMem 4368
  height : t.getMem 4376 = s.getMem 4376
  caps : ∀ i, i < 46 → t.getByte (capAt i) = s.getByte (capAt i)
  digits : ∀ i, i < 46 → t.getByte (digitAt i) = s.getByte (digitAt i)

variable {s t : MachineState}

theorem SameInputs.header_eq (eq : SameInputs s t) : header t = header s := by
  rw [header,header,eq.packedPos]

theorem SameInputs.bits_eq (eq : SameInputs s t) (i : ℕ) : bits t i = bits s i := by
  induction i with
  | zero => exact eq.bitsWord
  | succ i ih => rw [bits,bits,ih]

theorem SameInputs.position_eq (eq : SameInputs s t) (i : ℕ) :
    position t i = position s i := by
  induction i with
  | zero => exact eq.row
  | succ i ih => rw [position,position,ih,eq.bits_eq]
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem packed_low (u v x y b : Word) (c d : BitVec 8) (i : ℕ) (hi : i < 56) :
    (packed u x y b c d).getLsbD i = (packed v x y b c d).getLsbD i := by
  have cleared : ∀ j : Fin 56,
      (~~~(65535#64 <<< (0*16 : ℕ))).getLsbD j.val = false ∨
      (~~~(65535#64 <<< (1*16 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (4*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (5*8 : ℕ))).getLsbD j.val = false ∨
      (~~~(255#64 <<< (6*8 : ℕ))).getLsbD j.val = false := by decide +kernel
  simp only [packed,fields,replaceByte,replaceHalfword,BitVec.getLsbD_or,BitVec.getLsbD_and]
  rcases cleared ⟨i,hi⟩ with h|h|h|h|h <;> simp only [h,Bool.and_false]

variable {s t u v : MachineState}

def SameRows (u v : MachineState) : Prop :=
  ∀ i, i < 46 → ∀ j, j < 7 →
    extractByte (v.getMem (slot i)) j = extractByte (u.getMem (slot i)) j

theorem SameInputs.byte_eq (eq : SameInputs s t) (i : ℕ) (hi : i < 46)
    (j : ℕ) (hj : j < 7) : extractByte (item t i) j = extractByte (item s i) j := by
  simp only [item,eq.position_eq,eq.bits_eq,eq.caps i hi,eq.digits i hi]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [extractByte_getLsbD,extractByte_getLsbD,packed_low _ _ _ _ _ _ _ (j * 8 + b) (by omega)]

theorem SameInputs.ordinary (eq : SameInputs s t) (left : Ordinary s u) (right : Ordinary t v) :
    v.getMem 4096 = u.getMem 4096 ∧ SameRows u v := by
  refine ⟨right.head.trans (eq.header_eq.trans left.head.symm),?_⟩
  intro i hi j hj
  rw [right.saved i hi,left.saved i hi,eq.byte_eq i hi j hj]

theorem SameInputs.seek {height : Owner.Height} (eq : SameInputs s t)
    (left : Menu.AtSeek height s u) (right : Menu.AtSeek height t v) : SameRows u v := by
  intro i hi j hj
  rw [right.records i hi,left.records i hi,eq.byte_eq i hi j hj]
end
end Alias29.U2752.Signer.Scan.Stores.RingMeta

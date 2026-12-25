import PathLoads2752
import Alias29Reloc

/-! §3.4. Reference RV64 code to expand a path strip in place.
x21 = 1024 reaches the entire signature. x18 points to 36 five-word
records. Read each supplied high digit before replacing it with bit 128.
Only x28 through x31 are scratch registers. -/

namespace Alias29.U2752.PathUnpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 800000

abbrev Code := List (BitVec 32)
def disp (j : Nat) := BitVec.ofNat 12 (3152+8*j)
def slot (k o : Nat) := BitVec.ofNat 12 (40*k+o)
def store (k o : Nat) (op : BitVec 13) :=
  (slot k o).extractLsb' 5 7 ++ op ++ (slot k o).extractLsb' 0 5 ++ 0x23#7
def shift (op : BitVec 20) (n : Nat) := 0#6 ++ BitVec.ofNat 6 n ++ op

def piece (p n : Nat) : Code :=
  [disp (p/64) ++ 0xabe03#20, shift 0xe5e13 (p%64)] ++
  if p%64+n ≤ 64 then [] else
    [disp (p/64+1) ++ 0xabe83#20, shift 0xe9e93 (64-p%64), 0x01de6e33]

def splice (k n : Nat) : Code :=
  [shift 0xe1e13 (128-n), shift 0xe5e13 (128-n), slot k 32 ++ 0x93e83#20,
   shift 0xedf13 (128-n), shift 0xe9e93 (n-64), 0x01de6e33, 0x001f7f13]

def put (k : Nat) : Code := [store k 16 0x1f93, store k 24 0x1c93, store k 32 0x1e93]

def code (k p n : Nat) : Code :=
  piece p 64 ++ ([0x000e0f93] ++ (piece (p+64) (n-64) ++ (splice k n ++ put k)))

theorem size (k p n : Nat) : (code k p n).length ≤ 21 := by
  simp only [code, piece, splice, put, List.length_append]
  split <;> split <;> simp

private def check (w : BitVec 32) (i : Instr) : Bool :=
  match decodeInstruction w with
  | some (.base op) => decide (op = i)
  | _ => false

private theorem checked {w : BitVec 32} {i : Instr} (h : check w i = true) :
    decodeInstruction w = some (.base i) := by
  unfold check at h
  split at h
  · rename_i op eq
    rw [eq, of_decide_eq_true h]
  · contradiction

theorem loads {j : Nat} (hj : j < 344) :
    decodeInstruction (disp j ++ 0xabe03#20) = some (.base (.LD .x28 .x21 (disp j))) ∧
    decodeInstruction (disp j ++ 0xabe83#20) = some (.base (.LD .x29 .x21 (disp j))) ∧
    1024#64 + signExtend12 (disp j) = addr j := by
  have all : ∀ i : Fin 344,
      check (disp i ++ 0xabe03#20) (.LD .x28 .x21 (disp i)) = true ∧
      check (disp i ++ 0xabe83#20) (.LD .x29 .x21 (disp i)) = true ∧
      1024#64 + signExtend12 (disp i) = addr i := by decide +kernel
  obtain ⟨a,b,c⟩ := all ⟨j,hj⟩
  exact ⟨checked a,checked b,c⟩

theorem shifts (n : Nat) :
    decodeInstruction (shift 0xe5e13 n) = some (.base (.SRLI .x28 .x28 (BitVec.ofNat 6 n))) ∧
    decodeInstruction (shift 0xe9e93 n) = some (.base (.SLLI .x29 .x29 (BitVec.ofNat 6 n))) ∧
    decodeInstruction (shift 0xe1e13 n) = some (.base (.SLLI .x28 .x28 (BitVec.ofNat 6 n))) ∧
    decodeInstruction (shift 0xedf13 n) = some (.base (.SRLI .x30 .x29 (BitVec.ofNat 6 n))) := by
  have all : ∀ i : BitVec 6,
      check (0#6 ++ i ++ 0xe5e13#20) (.SRLI .x28 .x28 i) = true ∧
      check (0#6 ++ i ++ 0xe9e93#20) (.SLLI .x29 .x29 i) = true ∧
      check (0#6 ++ i ++ 0xe1e13#20) (.SLLI .x28 .x28 i) = true ∧
      check (0#6 ++ i ++ 0xedf13#20) (.SRLI .x30 .x29 i) = true := by decide +kernel
  obtain ⟨a,b,c,d⟩ := all (BitVec.ofNat 6 n)
  exact ⟨checked a,checked b,checked c,checked d⟩

theorem row {k : Nat} (hk : k < 36) :
    decodeInstruction (slot k 32 ++ 0x93e83#20) = some (.base (.LD .x29 .x18 (slot k 32))) ∧
    decodeInstruction (store k 16 0x1f93) = some (.base (.SD .x18 .x31 (slot k 16))) ∧
    decodeInstruction (store k 24 0x1c93) = some (.base (.SD .x18 .x28 (slot k 24))) ∧
    decodeInstruction (store k 32 0x1e93) = some (.base (.SD .x18 .x30 (slot k 32))) := by
  have all : ∀ i : Fin 36,
      check (slot i 32 ++ 0x93e83#20) (.LD .x29 .x18 (slot i 32)) = true ∧
      check (store i 16 0x1f93) (.SD .x18 .x31 (slot i 16)) = true ∧
      check (store i 24 0x1c93) (.SD .x18 .x28 (slot i 24)) = true ∧
      check (store i 32 0x1e93) (.SD .x18 .x30 (slot i 32)) = true := by decide +kernel
  obtain ⟨a,b,c,d⟩ := all ⟨k,hk⟩
  exact ⟨checked a,checked b,checked c,checked d⟩

#print axioms loads
#print axioms shifts
#print axioms row
end Alias29.U2752.PathUnpack

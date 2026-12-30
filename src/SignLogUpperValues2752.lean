import SignLogUpperNumber2752
import SignLogHeapTipDet2752

/-! Exact logical record values. See SignLogUpperHeap2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open Signer.Scan.Attached (Layer)
open LowerFrames (w count choose)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom)
open Alias29.Shortage (Ans)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 600

def layerNumber : Layer → Fin 3
  | .ht0 => 0
  | .ht1 => 1
  | .ht2 => 2

def value (r : Rec) := r.lo.toNat + 2^64 * r.hi.toNat

theorem packed (v : Ans) (d : ℕ) (hd : d = 55 ∨ d = 56) :
    (v.extractLsb' 0 64).toNat + 2^64 *
      ((rv64_remu (v.extractLsb' 128 64) 131 <<< d) |||
        (((v.extractLsb' 64 64) <<< (64-d)) >>> (64-d))).toNat =
    v.toNat % 2^(64+d) + (v.extractLsb' 128 64).toNat % 131 * 2^(64+d) := by
  let x := v.extractLsb' 64 64
  let y := v.extractLsb' 128 64
  have md : ((x <<< (64-d)) >>> (64-d)).toNat < 2^d := by
    rw [bv_shl_shr_toNat x (64-d) (by omega), show 64 - (64-d) = d by omega]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have dg : (rv64_remu y 131).toNat = y.toNat % 131 := rfl
  have small : (rv64_remu y 131).toNat <<< d < 2^64 := by
    rw [dg,Nat.shiftLeft_eq]
    rcases hd with rfl | rfl <;> omega
  rw [BitVec.or_comm,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.mod_eq_of_lt small,
      nat_lor_eq_add_of_shift md,dg,bv_shl_shr_toNat _ (64-d) (by omega),
      show 64 - (64-d) = d by omega]
  simp only [x,y,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  rcases hd with rfl | rfl <;> omega

theorem pair_value (l : Layer) (H : Heap) (i j : ℕ) (v : BitVec 256)
    (m : ℕ) (flag : BitVec 32) :
    value (pairRec l H i j v m flag) = (OwnerModel.labelDec v).val :=
  packed v 56 (.inr rfl)

theorem tip_value (l : Layer) (v : BitVec 256) (lk lab flag : BitVec 32) :
    value (tipRec l v lk lab flag) =
      (if layerNumber l = 0 then (OwnerModel.labelDec v).val else (UpperModel.shortDec v).val) := by
  cases l with
  | ht0 => exact packed v 56 (.inr rfl)
  | ht1 => exact packed v 55 (.inl rfl)
  | ht2 => exact packed v 55 (.inl rfl)

theorem value_eq (r s : Rec) : value r = value s ↔ r.lo = s.lo ∧ r.hi = s.hi := by
  unfold value
  constructor
  · intro e
    constructor <;> apply BitVec.eq_of_toNat_eq <;> omega
  · rintro ⟨l,h⟩
    rw [l,h]

theorem fresh_twin (rs : List Rec) (r : Rec) (fresh : value r ∉ rs.map value) :
    firstTwin rs r.lo r.hi = none := by
  rw [firstTwin,List.findIdx?_eq_none_iff]
  intro s mem
  have ne : value s ≠ value r := fun eq => fresh (List.mem_map.mpr ⟨s,mem,eq⟩)
  rw [ne_eq,value_eq] at ne
  simpa [Bool.and_eq_true,beq_iff_eq] using ne

#print axioms packed
#print axioms pair_value
#print axioms tip_value
#print axioms value_eq
#print axioms fresh_twin
end Alias29.U2752.LogHeap.Logical.Upper

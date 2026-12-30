import SignLogCapSeekLayout2752
import SignLogCapSeekWords2752

/-! Address bounds for the S11 seek layout. Frame i's slots run from start l i for
32·cap l i bytes. Every node's slots lie in [0x104000, 0x800000), the largest total
capacity being 63620. A slot read is therefore kept by any step that keeps memory
from 0x104000 up, as `Fixed` does. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
set_option autoImplicit false

variable {s t : M}

theorem start_succ (l : Tree) (i : ℕ) : start l (i+1) = start l i + 72 * cap l i := by
  unfold start
  rw [List.range_succ,List.map_append,List.sum_append]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]

theorem start_mono (l : Tree) {i j : ℕ} (le : i ≤ j) : start l i ≤ start l j := by
  induction le with
  | refl => exact le_rfl
  | step _ ih => rw [start_succ]; omega

theorem start_mod (l : Tree) (i : ℕ) : start l i % 8 = 0 := by
  induction i with
  | zero => unfold start; simp
  | succ i ih => rw [start_succ]; omega

theorem start_total (l : Tree) : start l 128 ≤ 0x104000 + 72*63620 := by
  cases l <;> decide +kernel

theorem nodes_le (l : Tree) : 2^(height l+1) ≤ 128 := by
  cases l <;> decide

/-- A frame's slots lie below 0x800000, for every frame up to 2^(H+1). -/
theorem frame_end (l : Tree) {i : ℕ} (hi : i < 2^(height l+1)) :
    start l i + 32 * cap l i ≤ 0x104000 + 72*63620 := by
  have a := start_mono l (show i+1 ≤ 128 by have := nodes_le l; omega)
  rw [start_succ] at a
  have := start_total l
  omega

theorem slot_toNat (l : Tree) {i j : ℕ} (hi : i < 2^(height l+1)) (hj : j ≤ cap l i) :
    (slot l i j).toNat = start l i + 32*j := by
  have := frame_end l hi
  unfold slot
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem slot_low (l : Tree) (i j : ℕ) : 0x104000 ≤ start l i + 32*j := by
  unfold start; omega

/-- The aligned doubleword of byte c of a used slot. -/
theorem slot_align (l : Tree) {i j c : ℕ} (hi : i < 2^(height l+1)) (hj : j < cap l i)
    (hc : c < 32) :
    0x104000 ≤ (alignToDword (slot l i j + BitVec.ofNat 64 c)).toNat := by
  have e := slot_toNat l hi (Nat.le_of_lt hj)
  have b := frame_end l hi
  have lo := slot_low l i j
  rw [alignToDword_toNat,BitVec.toNat_add,e,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : c < 2^64),Nat.mod_eq_of_lt (by omega)]
  have := start_mod l i
  omega

/-- A 32-bit read inside a used slot is kept. -/
theorem rd_slot (keep : ∀ q : Word, 0x104000 ≤ q.toNat → t.getMem q = s.getMem q)
    (l : Tree) {i j c : ℕ} (hi : i < 2^(height l+1)) (hj : j < cap l i) (hc : c < 32) :
    rd t (slot l i j + BitVec.ofNat 64 c) = rd s (slot l i j + BitVec.ofNat 64 c) :=
  rd_congr (keep _ (slot_align l hi hj hc))

/-- A doubleword read at an aligned offset of a used slot is kept. -/
theorem mem_slot (keep : ∀ q : Word, 0x104000 ≤ q.toNat → t.getMem q = s.getMem q)
    (l : Tree) {i j c : ℕ} (hi : i < 2^(height l+1)) (hj : j < cap l i) (hc : c < 32)
    (al : c % 8 = 0) :
    t.getMem (slot l i j + BitVec.ofNat 64 c) = s.getMem (slot l i j + BitVec.ofNat 64 c) := by
  apply keep
  have e := slot_toNat l hi (Nat.le_of_lt hj)
  have b := frame_end l hi
  have lo := slot_low l i j
  rw [BitVec.toNat_add,e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : c < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

#print axioms start_succ
#print axioms start_mono
#print axioms start_mod
#print axioms start_total
#print axioms frame_end
#print axioms slot_toNat
#print axioms slot_align
#print axioms rd_slot
#print axioms mem_slot
end Alias29.U2752.LogHeads.Bucket.Site.S11

import SignLogHeapRange2752
import SignLogCapLowerClear2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count w)
open LogHeads.Append (Node)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {l : Layer} {j k i n : ℕ} {p : Word}

def record (l : Layer) (j i : ℕ) := lists l j + w (32*i)

def live (l : Layer) (j n : ℕ) (p : Word) := ∃ i < n, p = record l j i

theorem monotone (le : j ≤ k) (hi : k ≤ count l) :
    (lists l j).toNat ≤ (lists l k).toNat := by
  induction k,le using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [list_step hi]
    exact (ih (by omega)).trans (Nat.le_add_right ..)

theorem past (hi : j < count l) :
    (lists l j).toNat + 72*capacity l j ≤ 0xfcf000 := by
  rw [← list_step hi]
  exact (list_span (l := l) (j := j+1) hi).2.1

theorem record_num (hi : j < count l) (bound : i ≤ capacity l j) :
    (record l j i).toNat = (lists l j).toNat + 32*i := by
  have := past hi
  rw [record,w,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem fresh (hi : j < count l) (bound : n < capacity l j) :
    ¬live l j n (record l j n) := by
  rintro ⟨i,lt,eq⟩
  have same := congrArg BitVec.toNat eq
  rw [record_num hi bound.le,record_num hi (lt.trans bound).le] at same
  omega

theorem grow (a : live l j n p) : live l j (n+1) p := by
  obtain ⟨i,lt,eq⟩ := a
  exact ⟨i,by omega,eq⟩

theorem latest (l : Layer) (j n : ℕ) : live l j (n+1) (record l j n) :=
  ⟨n,by omega,rfl⟩

structure Room (l : Layer) (j : ℕ) (p : Word) : Prop where
  lo : (lists l j).toNat ≤ p.toNat
  hi : p.toNat + 32 ≤ (lists l j).toNat + 32 * capacity l j
  align : p.toNat % 8 = 0

theorem room_live (hi : j < count l) (bound : n ≤ capacity l j) (a : live l j n p) :
    Room l j p := by
  obtain ⟨i,lt,rfl⟩ := a
  have align := (list_span hi.le).2.2
  constructor <;> rw [record_num hi (by omega)] <;> omega

theorem Room.bounds (a : Room l j p) (hi : j < count l) :
    0xc0000 ≤ p.toNat ∧ p.toNat+32 ≤ 0xfcf000 := by
  have h := past hi
  exact ⟨(list_span hi.le).1.trans a.lo, a.hi.trans (by omega)⟩

theorem Room.link (a : Room l j p) (hi : j < count l) :
    (p+28).toNat = p.toNat+28 := by
  have := a.bounds hi
  rw [BitVec.toNat_add,show (28 : Word).toNat = 28 by rfl,Nat.mod_eq_of_lt (by omega)]

theorem Room.node (a : Room l j p) (hi : j < count l) : Node p := by
  have h := a.bounds hi
  have align := a.align
  have high : (p+8).toNat = p.toNat+8 := by
    rw [BitVec.toNat_add,show (8 : Word).toNat = 8 by rfl,Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro e
    rw [e] at h
    exact absurd h.1 (by decide)
  · apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;> omega
  · apply accessValid_of_nat <;> rw [high] <;> (try unfold MEMORY_BYTES) <;> omega
  · apply accessValid_of_nat <;> rw [a.link hi] <;> (try unfold MEMORY_BYTES) <;> omega

theorem Room.fits (a : Room l j p) (hi : j < count l) :
    (p.truncate 32).zeroExtend 64 = p ∧
    ((p+28).truncate 32).zeroExtend 64 = p+28 ∧ p+28 ≠ 0 := by
  have h := a.bounds hi
  have link := a.link hi
  refine ⟨?_,?_,?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth]
    omega
  · intro eq
    rw [eq,show (0 : Word).toNat = 0 by rfl] at link
    omega

#print axioms monotone
#print axioms fresh
#print axioms room_live
#print axioms Room.node
#print axioms Room.fits
end Alias29.U2752.LogHeap.Meter

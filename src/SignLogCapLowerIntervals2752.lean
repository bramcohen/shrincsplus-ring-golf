import SignLogCapLowerSpatial2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

variable {l : Layer} {i j r k : Nat} {x y : Word}

theorem Room.earlier (lt : i < j) (hi : j < count l) (a : Room l i x) (b : Room l j y) :
    x.toNat + 32 ≤ y.toNat := by
  have edge := monotone (show i+1 ≤ j from lt) hi.le
  rw [list_step (lt.trans hi)] at edge
  have := a.hi
  have := b.lo
  omega

theorem record_gap (hi : i < count l) (hj : j < count l)
    (u : r < capacity l i) (v : k < capacity l j) (ne : i ≠ j ∨ r ≠ k) :
    (record l i r).toNat + 32 ≤ (record l j k).toNat ∨
    (record l j k).toNat + 32 ≤ (record l i r).toNat := by
  have a := room_live hi u (latest l i r)
  have b := room_live hj v (latest l j k)
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact .inl (a.earlier lt hj b)
  · rw [record_num hi u.le,record_num hi v.le]
    omega
  · exact .inr (b.earlier gt hi a)

theorem Room.middle (a : Room l i x) (hi : i < count l) :
    (x+16).toNat = x.toNat + 16 := by
  have := a.bounds hi
  exact BitVec.toNat_add_of_lt (by change x.toNat + 16 < 2^64; omega)

theorem middle_ne_tag (hi : i < count l) (hj : j < count l)
    (u : r < capacity l i) (v : k < capacity l j) :
    record l i r + 16 ≠ record l j k + 24 := by
  by_cases same : i = j ∧ r = k
  · obtain ⟨rfl,rfl⟩ := same
    rw [Ne,BitVec.add_right_inj]
    decide
  have a := room_live hi u (latest l i r)
  have b := room_live hj v (latest l j k)
  have bound := b.bounds hj
  have gap := record_gap hi hj u v (by tauto)
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [a.middle hi,BitVec.toNat_add_of_lt (by
    change (record l j k).toNat + 24 < 2^64; omega)] at h
  change (record l i r).toNat + 16 = (record l j k).toNat + 24 at h
  omega

#print axioms record_gap
#print axioms middle_ne_tag
end Alias29.U2752.LogHeap.Meter

import Uniform2754ImagesStream
import Alias29RingBatch
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Alias29.Shortage (qLow qLow_one)
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Alias29.Images.Ring
open Alias29.Images.FieldTree (Node)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 600
attribute [local irreducible] book

theorem serialRead (k : Wire.Packet) :
    (unpackWord (physicalQuery k).2 1).toNat = k.val / 2^64 % 2^64 := by
  change (unpackWord (BitVec.ofFin k) 1).toNat = _
  simp only [unpackWord,BitVec.extractLsb'_toNat,Nat.mul_one,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofFin]

theorem rowRead (k : Wire.Packet) (h : occupied k) (tag : k.val % 256 = 231) :
    (unpackWord (physicalQuery k).2 1).toNat / 2^26 % 64 < 2 := by
  rw [serialRead]
  rcases h with ⟨p,o,b⟩ | ⟨p,c,x,b⟩
  · rcases b with b|⟨r,_,_,t⟩
    · obtain ⟨r,_,_,t⟩ := Wire.belongs b
      rw [← t]
      unfold Wire.Ring.packet Wire.Ring.serial
      have := r.row.isLt
      have := r.site.isLt
      have := r.degree.isLt
      have := r.p.isLt
      omega
    · rw [← t] at tag
      unfold Wire.Root.packet at tag
      omega
  · have t : Wire.upper p c x.1.toFin x.2.toFin = k.val :=
      congrArg Fin.val (Sum.inl.inj b)
    rw [← t] at tag
    cases c <;> simp only [Wire.upper,Wire.header] at tag <;> omega

theorem later (q : Query) (tag : qLow q % 256 = 231)
    (row : 2 ≤ (unpackWord q.2 1).toNat / 2^26 % 64) :
    publicInput q ∧ qLow q ≠ 3 := by
  refine ⟨⟨fun h => ?_,?_⟩,by omega⟩
  · have := selectors h
    omega
  rintro ⟨k,hk⟩ rfl
  apply Nat.not_lt_of_ge row (rowRead k hk ?_)
  change (unpackWord (BitVec.ofFin k) 0).toNat % 65536 % 256 = 231 at tag
  simp only [unpackWord,BitVec.extractLsb'_toNat,Nat.mul_zero,Nat.shiftRight_zero,
    BitVec.toNat_ofFin] at tag
  omega

theorem batch_row (p : Batch) (i n : ℕ) (hn : n ≤ 35) (hl : 2 ≤ p.layer)
    (tag : p.hdr.toNat % 256 = 231) (x y : Node) :
    let q := ringQ p.hdr ((p.spec i).serial n) x y
    publicInput q ∧ qLow q ≠ 3 := by
  intro q
  apply later
  · unfold q ringQ
    rw [qLow_one]
    change p.hdr.toNat % 65536 % 256 = 231
    omega
  unfold q ringQ
  rw [query_word 1 _ _ (by decide)]
  change 2 ≤ ((p.spec i).serial n).toNat / 2^26 % 64
  simp only [Info.serial,Batch.spec,Batch.base]
  rw [BitVec.toNat_ofNat]
  have := p.hl
  omega
#print axioms batch_row
end
end Alias29.U2754.Images.Bank

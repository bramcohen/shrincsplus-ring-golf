import Uniform2754ImagesAddress
import Uniform2754CallsCell
namespace Alias29.U2754.Images
open Uniform2754.Calls ShrincsGolf ShrincsGolfCandidate.S2795.Wire
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 600

def physicalQuery (k : Wire.Packet) : Query := ⟨0,BitVec.ofFin k⟩
def occupied (k : Wire.Packet) :=
  (∃ p o, Wire.ownerRegion p o k) ∨ (∃ p c, Wire.upperAt p c (Wire.physical k))

theorem occupied_tag {k : Wire.Packet} (h : occupied k) : k.val % 8 ≠ 1 := by
  rcases h with ⟨p,o,h⟩ | ⟨p,c,x,h⟩
  · rcases h with h|⟨r,_,_,e⟩
    · obtain ⟨r,_,_,e⟩ := Wire.belongs h
      rw [← e]
      unfold Wire.Ring.packet
      omega
    · rw [← e]
      unfold Wire.Root.packet
      omega
  · have e : Wire.upper p c x.1.toFin x.2.toFin = k.val :=
      congrArg Fin.val (Sum.inl.inj h)
    rw [← e]
    cases c <;> simp only [Wire.upper,Wire.header] <;> omega

theorem separate (seed : BitVec 128) (a : Address) {k : Wire.Packet} (h : occupied k) :
    request seed a ≠ physicalQuery k := by
  intro eq
  have t := header seed a
  rw [eq] at t
  change (unpackWord (BitVec.ofFin k) 0).toNat = _ at t
  simp only [unpackWord,BitVec.extractLsb'_toNat,Nat.mul_zero,Nat.shiftRight_zero,
    BitVec.toNat_ofFin] at t
  apply occupied_tag h
  omega

#print axioms separate
end Alias29.U2754.Images

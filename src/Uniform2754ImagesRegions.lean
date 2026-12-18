import Uniform2754ImagesSeparate
import Alias29ColumnFamilyAddresses
namespace Alias29.U2754.Images
open Uniform2754.Calls ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Shortage (qLow)
open Alias29.Shortage.Keys.Family (region)
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 600

def upperDomain (q : Query) := qLow q = 0x3200 ∨ ∃ l, 1 ≤ l ∧ l ≤ 3 ∧ region l q

theorem selectors {q : Query} (h : upperDomain q) :
    qLow q % 4096 = 512 ∨ qLow q % 4096 = 260 ∨
    qLow q % 4096 = 516 ∨ qLow q % 4096 = 772 := by
  rcases h with h|⟨l,a,b,_,h⟩
  · omega
  rw [if_neg (by omega : l ≠ 0)] at h
  omega

theorem outside_tree {q : Query} (h : upperDomain q) (seed : BitVec 128) (a : Address) :
    request seed a ≠ q := by
  rintro rfl
  have s := selectors h
  unfold qLow at s
  rw [header] at s
  omega

theorem outside_search {q : Query} (h : upperDomain q) {k : Wire.Packet} (hk : occupied k) :
    physicalQuery k ≠ q := by
  rintro rfl
  have s := selectors h
  have e : qLow (physicalQuery k) = k.val % 65536 := by
    change (unpackWord (BitVec.ofFin k) 0).toNat % 65536 = _
    simp only [unpackWord,BitVec.extractLsb'_toNat,Nat.mul_zero,Nat.shiftRight_zero,
      BitVec.toNat_ofFin]
    omega
  rw [e] at s
  rcases hk with ⟨p,o,b⟩ | ⟨p,c,x,b⟩
  · rcases b with b|⟨r,_,_,t⟩
    · obtain ⟨r,_,_,t⟩ := Wire.belongs b
      rw [← t] at s
      unfold Wire.Ring.packet at s
      omega
    · rw [← t] at s
      unfold Wire.Root.packet at s
      omega
  · have t : Wire.upper p c x.1.toFin x.2.toFin = k.val :=
      congrArg Fin.val (Sum.inl.inj b)
    rw [← t] at s
    cases c <;> simp only [Wire.upper,Wire.header] at s <;> omega

#print axioms outside_search
#print axioms outside_tree
end Alias29.U2754.Images

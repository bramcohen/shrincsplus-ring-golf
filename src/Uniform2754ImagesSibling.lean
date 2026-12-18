import Uniform2754ImagesContext
import Alias29ColumnFamilyProduce
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolfCandidate.S2795.Wire
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 600

theorem leaf_input {q : Query} (h : Family.Ht.available q) : publicInput q := by
  simp only [Family.Ht.available,List.mem_cons,List.not_mem_nil,or_false] at h
  constructor
  · intro t
    have := selectors t
    omega
  rintro ⟨k,hk⟩ rfl
  have e : qLow (physicalQuery k) = k.val % 65536 := by
    change (unpackWord (BitVec.ofFin k) 0).toNat % 65536 = _
    simp only [unpackWord,BitVec.extractLsb'_toNat,Nat.mul_zero,Nat.shiftRight_zero,
      BitVec.toNat_ofFin]
    omega
  rw [e] at h
  rcases hk with ⟨p,o,b⟩ | ⟨p,c,x,b⟩
  · rcases b with b|⟨r,_,_,t⟩
    · obtain ⟨r,_,_,t⟩ := Wire.belongs b
      rw [← t] at h
      unfold Wire.Ring.packet at h
      omega
    · rw [← t] at h
      unfold Wire.Root.packet at h
      omega
  · have t : Wire.upper p c x.1.toFin x.2.toFin = k.val :=
      congrArg Fin.val (Sum.inl.inj b)
    rw [← t] at h
    cases c <;> simp only [Wire.upper,Wire.header] at h <;> omega

theorem leaf_table (x : Input book) :
    Family.Ht.Agree (Final.table (context x)) (Final.table x.1) := by
  intro q h
  unfold Final.table Alias29.Contest.extend
  split
  next hd => exact if_pos (leaf_input h)
  rfl

theorem sibling {A : Type} {l : ℕ} (g : Family.Layout A l) (seed : BitVec 128)
    (a : A) (x : Input book) :
    Family.carry g seed a (context x) = Family.carry g seed a x.1 :=
  congrArg BitVec.toNat (Family.Ht.stable _ _ (leaf_table x) _ _)

#print axioms sibling
end
end Alias29.U2754.Images.Bank

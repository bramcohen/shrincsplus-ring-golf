import Uniform2754ImagesTotal
import Alias29ColumnSaltAddress
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Alias29.Shortage (qLow qLow_one)
open Short2755.Primary.RootGame.Alias29.External.Projection
open Short2755.Primary.RootGame.Counter92 (Salt)
noncomputable section
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 600

theorem visible {q : Query} (h : qLow q = 3 ∨ qLow q = 2) : publicInput q := by
  constructor
  · intro b
    have := selectors b
    omega
  rintro ⟨k,hk⟩ rfl
  have e : qLow (physicalQuery k) = k.val % 65536 := by
    change (ShrincsGolfCandidate.S2795.Wire.unpackWord (BitVec.ofFin k) 0).toNat % 65536 = _
    simp only [ShrincsGolfCandidate.S2795.Wire.unpackWord,BitVec.extractLsb'_toNat,
      Nat.mul_zero,Nat.shiftRight_zero,BitVec.toNat_ofFin]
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

attribute [local irreducible] book
abbrev MsgSlot := {q : ↥book // qLow q.val = 3}
def slot (r : Salt) (m : Message) : MsgSlot :=
  ⟨⟨msg r m,included rfl⟩,by change qLow (msg r m) = 3; rw [msg,qLow_one]; rfl⟩
def saltSlot (sk : SecretKey) (m : Message) : ↥book := ⟨secretAt sk m,included rfl⟩
def series (m : Message) (r : Salt) (n : ℕ) (hn : n ≤ 2^64) : Fin n ↪ MsgSlot where
  toFun i := slot (r+(i.val:Salt)) m
  inj' := by
    intro i j h
    have a : msg (r+(i.val:Salt)) m = msg (r+(j.val:Salt)) m :=
      congrArg (fun t : MsgSlot => t.val.val) h
    have eq := congrArg ZMod.val (add_left_cancel (msg_inj a).1)
    rw [ZMod.val_natCast,ZMod.val_natCast] at eq
    have hi : i.val < 2^92 := by omega
    have hj : j.val < 2^92 := by omega
    exact Fin.ext (((Nat.mod_eq_of_lt hi).symm.trans eq).trans (Nat.mod_eq_of_lt hj))
#print axioms visible
#print axioms series
end
end Alias29.U2754.Images.Bank

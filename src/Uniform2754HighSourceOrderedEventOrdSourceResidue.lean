import Uniform2754HighSourceOrderedEventOrdSourceSeries

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def residue (x y : ℕ) := (x+2049-y%2049)%2049

theorem residue_spec (x y : ℕ) : residue x y + y ≡ x [MOD 2049] := by
  unfold Nat.ModEq residue
  omega

theorem residue_add (x y z : ℕ) :
    residue (x+z) y = (residue x y + z)%2049 := by
  unfold residue
  omega

theorem residue_mul (x y m : ℕ) :
    residue (x*m) (y*m) = (residue x y * m)%2049 := by
  have h := (residue_spec x y).mul_right m
  rw [add_mul] at h
  have he := Nat.ModEq.add_right_cancel' (y*m) ((residue_spec (x*m) (y*m)).trans h.symm)
  change residue (x*m) (y*m) % 2049 = _ at he
  exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2049))).symm.trans he

def startAt (sib x d k : ℕ) := residue (sib*2^d) (x*2^k)

theorem offset_eq (sib x d k i : ℕ) :
    offset (startAt sib x d k) i =
      residue (sib*2^(d+i)+1024) (x*2^(k+i)) := by
  rw [residue_add,pow_add,pow_add,←mul_assoc,←mul_assoc,residue_mul,Nat.mod_add_mod]
  rfl

#print axioms offset_eq
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

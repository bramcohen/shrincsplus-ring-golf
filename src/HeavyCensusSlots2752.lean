import HeavySetEnd2752
import Mathlib.Data.Nat.Pairing

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace CensusIndex
open _root_.Uniform2752.Heavy.Final
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice

abbrev Item := _root_.Uniform2752.Heavy.Final.Profile

def candidate (r : Row) (s : State) (i : ℕ) : Item :=
  let c := min r.lanes s.center
  if r.last % 4 = 0 then
    ⟨c,s.count,min s.count ((s.flags.testBit 3 || s.center != 0).toNat +
      (s.flags.testBit 2).toNat + (s.flags.testBit 1).toNat),i⟩
  else ⟨c,s.count,floorHigh s + i,0⟩

theorem slot_candidate (r : Row) (s : State) (i : ℕ) :
    slot r s (candidate r s i) = i := by
  by_cases h : r.last % 4 = 0 <;> simp [candidate,slot,h]

theorem recover {r : Row} {s : State} {p : Item} (h : fits r s p) :
    candidate r s (slot r s p) = p := by
  obtain ⟨c,a,_,z⟩ := bounds h
  by_cases e : r.last % 4 = 0
  · rw [if_pos e] at z
    simp only [candidate,if_pos e,slot]
    exact _root_.Uniform2752.Heavy.Final.Profile.ext c.symm a.symm z.symm rfl
  · rw [if_neg e] at z
    simp only [candidate,if_neg e,slot]
    exact _root_.Uniform2752.Heavy.Final.Profile.ext c.symm a.symm (Nat.add_sub_of_le z.2) z.1.symm

def code (p : Item) := Nat.pair (Nat.pair p.center p.recent) (Nat.pair p.high p.mid)

theorem injective : Function.Injective code := by
  intro p q eq
  obtain ⟨a,b⟩ := Nat.pair_eq_pair.mp eq
  obtain ⟨c,r⟩ := Nat.pair_eq_pair.mp a
  obtain ⟨h,m⟩ := Nat.pair_eq_pair.mp b
  exact _root_.Uniform2752.Heavy.Final.Profile.ext c r h m

#print axioms slot_candidate
#print axioms recover
#print axioms injective
end CensusIndex
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

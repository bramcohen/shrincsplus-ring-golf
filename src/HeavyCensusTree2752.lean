import HeavySetEnd2752
import Mathlib.Data.Nat.Pairing
import Std.Data.TreeMap.Lemmas

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace CensusIndex
open _root_.Uniform2752.Heavy.Final
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice

set_option maxHeartbeats 1300000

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

abbrev Table := Std.TreeMap ℕ ℕ

def read (t : Table) (p : Item) := t.getD (code p) 0

def credit (t : Table) (p : Item) (w : ℕ) :=
  t.insert (code p) (read t p + w)

theorem read_credit (t : Table) (x p : Item) (w : ℕ) :
    read (credit t x w) p = read t p + if x = p then w else 0 := by
  by_cases e : x = p
  · subst x
    simp [read,credit]
  · have a : compare (code x) (code p) ≠ .eq :=
      fun h => e (injective (Std.LawfulEqOrd.eq_of_compare h))
    simp [read,credit,Std.TreeMap.getD_insert,a,e]

def deposit (r : Row) (s : State) (w i : ℕ) (t : Table) :=
  let x := candidate r s i
  if compatible r s x.recent x.high x.mid then credit t x w else t

theorem deposit_read (r : Row) (s : State) (w i : ℕ) (t : Table) (p : Item) :
    read (deposit r s w i t) p =
      read t p + if fits r s p ∧ slot r s p = i then w else 0 := by
  have e : fits r s p ∧ slot r s p = i ↔
      compatible r s (candidate r s i).recent (candidate r s i).high (candidate r s i).mid = true ∧
        candidate r s i = p := by
    constructor
    · rintro ⟨h,rfl⟩
      rw [recover h]
      exact ⟨h.2,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨⟨by unfold candidate; split <;> rfl,h⟩,slot_candidate r s i⟩
  simp only [deposit,e]
  split <;> rename_i a <;> simp [a,read_credit]

def addEntry (r : Row) (t : Table) (v : State × ℕ) :=
  deposit r v.1 v.2 1 (deposit r v.1 v.2 0 t)

theorem entry_read (r : Row) (t : Table) (v : State × ℕ) (p : Item) :
    read (addEntry r t v) p = read t p + if fits r v.1 p then v.2 else 0 := by
  rw [addEntry,deposit_read,deposit_read]
  by_cases h : fits r v.1 p
  · have u := (bounds h).2.2.1
    rcases show slot r v.1 p = 0 ∨ slot r v.1 p = 1 by omega with e|e <;> simp [h,e]
  simp [h]

end CensusIndex
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

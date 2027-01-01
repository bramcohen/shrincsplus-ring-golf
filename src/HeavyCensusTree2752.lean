import HeavyCensusSlots2752
import Std.Data.TreeMap.Lemmas

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace CensusIndex
open _root_.Uniform2752.Heavy.Final
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice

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

#print axioms read_credit
#print axioms deposit_read
#print axioms entry_read
end CensusIndex
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

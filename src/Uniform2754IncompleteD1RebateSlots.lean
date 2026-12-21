import Uniform2754LatePrefixSignals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset

def highSlots (s : State) :=
  (range 3).filter fun i => s.flags.testBit (i+1) = true

def highCount (s : State) :=
  (s.flags.testBit 3 || s.center != 0).toNat + (s.flags.testBit 2).toNat + (s.flags.testBit 1).toNat

theorem slotsBound (s : State) : (highSlots s).card ≤ highCount s := by
  unfold highSlots highCount
  rw [range_add_one,range_add_one,range_add_one,range_zero]
  simp only [filter_insert, filter_empty]
  cases s.flags.testBit 3 <;> cases s.flags.testBit 2 <;>
    cases s.flags.testBit 1 <;> cases (s.center != 0) <;>
    simp

variable {r : Row} {E W : ℕ → Prop} {s : State}

open scoped Classical
noncomputable def discounts (r : Row) (E : ℕ → Prop) (states : ℕ → State) :=
  (range (r.last+1)).filter fun t => E t ∧ rebate r t (states t) = true

theorem discountSlots (states : ℕ → State)
    (seen : ∀ t ≤ r.last, Signals r t (states t) E W)
    (done : Signals r (r.last+1) s E W) :
    (discounts r E states).card ≤ highCount s := by
  let f (t : ℕ) := slot r t - 1
  have facts (t : ℕ) (h : t ∈ discounts r E states) :
      t ≤ r.last ∧ r.last ≤ t+8 ∧ 1 ≤ slot r t ∧ slot r t ≤ 3 := by
    obtain ⟨mem,_,reb⟩ := mem_filter.mp h
    have le := Nat.le_of_lt_succ (mem_range.mp mem)
    have late := ((rebate_spec _ _ _).mp reb).1
    refine ⟨le,late,?_,(slot_late r le late).2.2⟩
    unfold slot Row.block
    omega
  have diff {u t : ℕ} (hu : u ∈ discounts r E states) (ht : t ∈ discounts r E states)
      (lt : u < t) : f u ≠ f t := by
    obtain ⟨a,b,c,_⟩ := facts u hu
    obtain ⟨x,y,z,_⟩ := facts t ht
    intro eq
    apply (seen t x).disjoint x (mem_filter.mp ht).2.2 lt b (mem_filter.mp hu).2.1
    apply (slot_eq r (slot_late r a b).1 (slot_late r x y).1).mp
    unfold f at eq
    omega
  have inj : Set.InjOn f ↑(discounts r E states) := by
    intro u hu t ht eq
    exact le_antisymm (Nat.le_of_not_lt fun lt => diff ht hu lt eq.symm)
      (Nat.le_of_not_lt fun lt => diff hu ht lt eq)
  have sub : (discounts r E states).image f ⊆ highSlots s := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    obtain ⟨a,b,c,d⟩ := facts t ht
    unfold f
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (done _).mpr ⟨t,(slot_late r a b).1,by omega,by omega,.inl (mem_filter.mp ht).2.1⟩⟩
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_card sub).trans (slotsBound s))

#print axioms discountSlots
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

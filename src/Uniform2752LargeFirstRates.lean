import Uniform2752LargeFirstMix
import Uniform2752LargeFirstSlots

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Slots

def single (s : Slots) (j : ℕ) (z : Fin 11) (i h : FirstState) (m : Fin 15)
    (a : Fin 4) (forced : Bool) :=
  ∑ D : Miss, if pass j z D i h then
    if forced then s.law.pay (some a) i h m D * s.weight D
    else s.law.pay none i h m D * s.weight (D.erase a)
  else 0

theorem decompose (s : Slots) (j : ℕ) (z : Fin 11) (i h : FirstState) (m : Fin 15) :
    (s.modified j z).pay i h m =
      ∑ a, (s.free a * s.single j z i h m a false +
        s.force a * s.single j z i h m a true) := by
  simp only [modified,single,mul_sum,← sum_add_distrib,Bool.false_eq_true,if_false,if_true]
  rw [sum_comm (s := (univ : Finset (Fin 4)))]
  refine sum_congr rfl fun D _ => ?_
  by_cases hD : pass j z D i h
  · simp only [if_pos hD,freeWeight,mul_sum,sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun a _ => ?_
      ring
    · refine sum_subset (subset_univ _) fun a _ ha => ?_
      have bad : ¬ s.law.feasible (some a) i h m := fun f => ha (f.2.2.1 a rfl)
      simp [Law.pay,bad]
  · simp [hD]

end Slots

structure Rates where
  law : Fin 11 → Law
  price : ℕ → ℚ
  nonneg : ∀ t, 0 ≤ price t
  guard : Bool → Fin 34 → ℚ

namespace Rates

def slots (r : Rates) (v : Front) (j : ℕ) (z : Fin 11) : Slots where
  law := r.law z
  cost a := r.price (Front.slot z a)
  free a := v.free j (Front.slot z a)
  force a := v.force j (Front.slot z a)
  cost0 _ := r.nonneg _
  free0 _ := v.free0 ..
  force0 _ := v.force0 ..

def inputs (r : Rates) (v : Front) (j : ℕ) :=
  inputsOf j (r.slots v j) v.normal v.normal0 r.guard

theorem retained (r : Rates) (v : Front) (j : ℕ) (z : Fin 11) (i h : FirstState) (m : Fin 15) :
    ((r.inputs v j).changeAt j z).pay i h m =
      ((r.slots v j z).modified j z).pay i h m := by
  rw [Inputs.changeAt]
  split
  · next hz =>
    have pre (a : Fin 4) := v.outside j (Front.slot z a) (Or.inl (by unfold Front.slot; omega))
    rw [Slots.decompose]
    exact (sum_eq_zero fun a _ => by simp [slots,(pre a).1,(pre a).2]).symm
  · rfl

end Rates

#print axioms Slots.decompose
#print axioms Rates.retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover

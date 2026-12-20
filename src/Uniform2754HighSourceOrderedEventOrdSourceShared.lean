import Uniform2754HighSourceOrderedEventOrdSourcePass
import Uniform2754HighSourceOrderedEventOrdSourceDiscount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows
namespace Assignment
variable {charges : Nat} (r : Assignment) (c : Clock) (f : Bill.Fields)
    (plans : Plans charges)

def ratings :=
  acc (fun i => (if r.index f i then 0 else 1) +
    acc (fun d => if r.allowed c f i d then 0 else 1) 4) f.m

def budget (d : Nat) :=
  if c.tick d ≤ c.j then 2^48
  else Plans.additive plans r.site (c.g d) (c.column d) f.m

def excess :=
  acc (fun d => f.miss d - r.budget c f plans d) 4

theorem acc_none (g : Nat → Nat) (m : Nat) (h : ∀ i < m, g i = 0) : acc g m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [acc,h m (Nat.lt_succ_self _),Nat.add_zero]
    exact ih (fun i hi => h i (by omega))

theorem discounted (hm : f.m ≤ 8) (hj : ∀ d < 4, c.column d < 26)
    (hr : r.ratings c f = 0) (hb : r.excess c f plans = 0) :
    r.failures c f plans = 0 := by
  unfold failures
  apply Nat.add_eq_zero_iff.mpr
  refine ⟨hr,acc_none _ _ ?_⟩
  intro d hd
  unfold excess at hb
  have he := Nat.le_of_sub_eq_zero (acc_zero hb hd)
  apply if_pos
  refine Nat.le_trans he ?_
  unfold budget Clock.unpaid
  split
  · exact Nat.le_refl _
  exact Plans.discount _ _ _ _ _ hm (hj d hd)

#print axioms discounted
end Assignment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

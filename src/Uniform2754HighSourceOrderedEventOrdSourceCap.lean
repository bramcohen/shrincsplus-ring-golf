import Uniform2754HighSourceOrderedEventOrdSourceAggregate
import Uniform2754HighSourceOrderedEventOrdSourceProjection

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

namespace Family
variable (a : Family) (c : Clock) (w : Nat → Nat → Nat)
    {charges : Nat} (plans : Plans charges) (r : Assignment)

def Shared : Prop :=
  ∀ d < 4, c.j < c.tick d → ∀ b < 2,
    safe (aggregate (w d) b a.m) (a.bias d b) = true

def Within : Prop :=
  ∀ d < 4, c.j < c.tick d → ∀ i < a.m, ∀ j < 26,
    field (Plans.vector plans (r.site i) (c.g d)) 49 j ≤ field (w d i) 49 j

theorem cap_bound (hs : a.Shared c w) (hw : a.Within c w plans r) (hm : a.m ≤ 8)
    (d : Nat) (hd : d < 4) (hj : c.column d < 26) :
    a.floor c d ≤ c.unpaid plans r.site a.m d := by
  unfold floor Clock.unpaid
  split
  · exact Nat.le_refl _
  next h =>
    have he := Nat.lt_of_not_ge h
    apply Nat.le_trans _ (Plans.discount _ _ _ _ _ hm hj)
    rw [Plans.additive_eq _ _ _ _ _ hm hj]
    apply Nat.sub_le_sub_left
    have hx := aggregate_bound (fun i => Plans.vector plans (r.site i) (c.g d)) (w d)
      a.m (c.column d) (a.bias d (c.column d%2)) hm hj
      (fun i hi => hw d hd he i hi _ hj) (hs d hd he _ (Nat.mod_lt _ (by decide)))
    simpa only [Plans.field_vector] using hx

#print axioms cap_bound
end Family
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

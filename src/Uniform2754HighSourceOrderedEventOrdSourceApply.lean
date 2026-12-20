import Uniform2754HighSourceOrderedEventOrdSourceCap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

namespace Family
variable {a : Family} {c t : Clock} {w : Nat → Nat → Nat}
    {charges : Nat} {plans : Plans charges} {r : Assignment}

theorem apply_cap (hs : a.Shared c w) (hw : a.Within c w plans r)
    (hr : r.ratings c a.basis = 0) (ht : c.Same t)
    (hm : a.m ≤ 8) (hq : t.q ≤ 53) (data : Bill.Fields) :
    r.failures t (a.project t data) plans = 0 := by
  apply Nat.add_eq_zero_iff.mpr
  constructor
  · change r.ratings t a.basis = 0
    have he : c.rate = t.rate := funext (fun d => funext (fun x => funext (ht.rate d x)))
    unfold Assignment.ratings Assignment.allowed at hr ⊢
    rw [he] at hr
    exact hr
  apply Assignment.acc_none
  intro d hd
  apply if_pos
  change a.floor t d ≤ t.unpaid plans r.site a.m d
  refine cap_bound a t w plans r ?_ ?_ hm d hd ?_
  rotate_right
  · unfold Clock.column
    split <;> omega
  · intro i hi he
    exact hs i hi (Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt he ((ht.early i).mp h)))
  intro i hi he
  rw [←ht.g]
  exact hw i hi (Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt he ((ht.early i).mp h)))

#print axioms apply_cap
end Family
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

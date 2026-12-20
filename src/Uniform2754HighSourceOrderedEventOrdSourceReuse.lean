import Uniform2754HighSourceOrderedEventOrdSourceTransport

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows
namespace Family
variable {charges : Nat} {a : Family} {c t : Clock}
    {plans : Plans charges} {r : Assignment}

theorem defects_eq (a : Family) (plans : Plans charges) (r : Assignment)
    (h : c.Same t) : a.defects c plans r = a.defects t plans r := by
  simp only [defects,Assignment.ratings,Assignment.allowed,h.rate,h.early,checks,h.g]
  congr 1

theorem reuse (h : a.defects c plans r = 0) (hs : c.Same t)
    {f : Bill.Fields} (hf : a.Fits t f) (hm : a.m ≤ 8) (hj : ∀ d < 4, t.column d < 26) :
    r.failures t f plans = 0 := by
  rw [defects_eq a plans r hs] at h
  obtain ⟨hn,ha,hb,hw⟩ := hf
  apply Nat.add_eq_zero_iff.mpr
  constructor
  · have hr := (Nat.add_eq_zero_iff.mp h).1
    change r.ratings t f = 0
    unfold Assignment.ratings Assignment.index Assignment.allowed
    rw [hn,ha,hb]
    exact hr
  apply Assignment.acc_none
  intro d hd
  apply if_pos
  rw [hn]
  exact Nat.le_trans (hw d hd) (below a t plans r h hm d hd (hj d hd))

#print axioms reuse
end Family
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

import Uniform2754HighSourceOrderedEventOrdSourceCatalog

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

namespace Family
variable (a : Family) (t : Clock) (data : Bill.Fields)

def project : Bill.Fields :=
  {data with m := a.m, q := t.q, alpha := a.alpha, beta := a.beta, miss := a.floor t}

theorem fits_project : a.Fits t (a.project t data) :=
  ⟨rfl,rfl,rfl,fun _ _ => Nat.le_refl _⟩

end Family

namespace Catalog
variable (a : Catalog) {charges : Nat} (plans : Plans charges)

theorem projected {lo len : Nat} (h : a.tally plans lo len = 0)
    (n : Nat) (hl : lo ≤ n) (hu : n < lo+len)
    (t : Clock) (ht : a.clock.Same t) (data : Bill.Fields)
    (hm : (a.chosen n).m ≤ 8) (hq : t.q ≤ 53) :
    (a.row n).failures t ((a.chosen n).project t data) plans = 0 := by
  refine a.accepted plans h n hl hu ht (Family.fits_project _ _ _) hm ?_
  intro d _
  unfold Clock.column
  split <;> omega

#print axioms projected
end Catalog
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

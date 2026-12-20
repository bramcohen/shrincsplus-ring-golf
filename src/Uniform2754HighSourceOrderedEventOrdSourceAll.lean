import Uniform2754HighSourceOrderedEventOrdSourceAudit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

namespace Plans
variable {charges : Nat} (plans : Plans charges)

def Checked (age G start n : Nat) : Prop :=
  ∀ tc, start ≤ tc → tc < start+n → ∀ r, r ≤ 2^age →
    ∀ g, g < age+10 → valid plans ⟨age,1024+r,tc,G⟩ g = true

theorem of_slice {age G start n : Nat} (h : slice plans age G start n = 0) :
    Checked plans age G start n :=
  fun _ hl hr _ hx _ hg => valid_at plans h hl hr hx hg

theorem combine {age G start n m : Nat}
    (l : Checked plans age G start n) (r : Checked plans age G (start+n) m) :
    Checked plans age G start (n+m) := by
  intro tc hl hr
  by_cases h : tc < start+n
  · exact l tc hl h
  exact r tc (Nat.le_of_not_lt h) (by omega)

def Audited := ∀ age G, 2 ≤ G → G ≤ 7 → age < G →
  Checked plans age G (2^G) (2^G)

#print axioms combine
end Plans
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

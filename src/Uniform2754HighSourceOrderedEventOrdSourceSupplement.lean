import Uniform2754HighSourceOrderedEventOrdSourceConditional

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

namespace Assignment
variable (r : Assignment) (c : Clock) (f : Bill.Fields)

def extra (i d : Nat) : Bool :=
  c.conditional d (r.site (r.pick i)) false ≤ f.alpha i d &&
  c.conditional d (r.site (r.pick i)) true ≤ f.beta i d

def supplement :=
  acc (fun i => acc (fun d => if r.extra c f i d then 0 else 1) 4) f.m

theorem extra_ok (h : r.supplement c f = 0) (i d : Nat) (hi : i < f.m) (hd : d < 4) :
    c.conditional d (r.site (r.pick i)) false ≤ f.alpha i d ∧
    c.conditional d (r.site (r.pick i)) true ≤ f.beta i d := by
  unfold supplement at h
  have he := acc_zero (acc_zero h hi) hd
  simp [extra] at he
  exact he

theorem supplement_eq {t : Clock} (h : c.Same t) :
    r.supplement c f = r.supplement t f := by
  have he (i d : Nat) : r.extra c f i d = r.extra t f i d := by
    unfold extra
    rw [h.conditional,h.conditional]
  simp only [supplement,he]

#print axioms extra_ok
#print axioms supplement_eq
end Assignment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

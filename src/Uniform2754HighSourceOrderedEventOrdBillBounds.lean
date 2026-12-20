import Uniform2754HighSourceOrderedEventOrdBillFields

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill

open _root_.Alias29.FastRows

def countBad (n : Nat) (f : Nat → Bool) :=
  acc (fun i => if f i then 0 else 1) n

def monotone (v : Nat → Nat) := countBad 16 (fun i => decide (v i ≤ v (i+1)))

namespace Fields
variable (a : Fields)

def bad :=
  countBad 4 (fun d => decide (a.miss d ≤ a.D) && decide (a.fees d ≤ a.F)) +
  countBad a.m (fun i => countBad 4 (fun d => decide (a.alpha i d ≤ a.D)) == 0)

def defects (t : Nat) (limit : Nat → Nat) :=
  a.bad + monotone limit + a.page.rejected 1 limit (a.denom t)

#print axioms defects
end Fields
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill

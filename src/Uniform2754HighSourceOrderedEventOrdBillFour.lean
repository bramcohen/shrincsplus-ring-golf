import Uniform2754HighSourceOrderedEventOrdBillMatrix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill

structure Path where
  active : Nat
  companion : Nat
  spent : Nat

def step (D a b : Nat) (hit : Bool) (v : Path) : Path :=
  let pass := if hit then 0 else 1
  ⟨2*((D-a)*v.active + a*pass*v.active + b*v.companion),
   (D+b)*pass*(v.companion+v.spent), 2*(D+b)*v.spent⟩

def single (D r : Nat) (a b : Nat → Nat) (hit : Nat → Bool) :=
  let move := fun d => step D (a d) (b d) (hit d)
  (move 0 (move 1 (move 2 (move 3 ⟨1,r,1⟩)))).active

def chain (D r : Nat) (a b : Nat → Nat → Nat) (hit : Nat → Bool) : Nat → Nat
  | 0 => 1
  | m+1 => chain D r a b hit m * single D r (a m) (b m) hit

def marker (D m r : Nat) (a b : Nat → Nat → Nat) (miss : Nat → Nat) (hit : Nat → Bool) :=
  let fee := fun d => if hit d then miss d else D
  (fee 0 * (fee 1 * (fee 2 * fee 3))) * chain D r a b hit m

#print axioms marker
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill

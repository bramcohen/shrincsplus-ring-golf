import Uniform2754HighSourceOrbitFirst
import Alias29PinReuse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 15000

variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ)
def generation (s : Shape) (a : Seat) := atSeat (s.a,1,s.b) a
def coordinate (s : Shape) (a : Seat) := atSeat (0,1,size s.b) a

theorem descriptor (a : Seat) (x : Ticket) (h : prep (base s k y i) a x) :
    Partial.markAt (Event.path k x) (Event.path k y) i (generation s a) (coordinate s a) := by
  cases a with
  | A => exact ⟨by cases s <;> decide,(by have := size_pos s.a;change 0 ≤ size s.a;omega),h⟩
  | B => exact ⟨by cases s <;> decide,by cases s <;> decide,h⟩
  | C => exact ⟨(by have := size_pos s.b;change 0 ≤ size s.b;omega),le_rfl,h.1⟩

theorem atRight (a : Seat) (m : coordinate s a=size (generation s a)) : a=.C := by
  cases a with
  | A => have := size_pos s.a;change 0=size s.a at m;omega
  | B => exact False.elim ((by decide : (1:ℤ) ≠ size 1) m)
  | C => rfl

theorem childAway (x : Ticket) (h : prep (base s k y i) .C x)
    (d : ℕ) (m : s.b < d) (e : d < 2) :
    (Event.path k x).site (i+1+d) ≠ (Event.path k y).site (i+1+d) := by
  have p : d = 1 := by omega
  have q : s.b = 0 := by omega
  have z := (base s k y i).atC x h
  rw [q] at z
  intro eq
  obtain ⟨w,l,u,b⟩ := Deck.targetBand k y i d
  rw [←eq,p] at b
  rw [p] at l u
  have a : Geometry.same (2*(1024+size 0)) w := z.symm.trans b
  simp [size,Geometry.same] at a l u
  omega

theorem priorCheck (a : Seat) (x : Ticket) (h : prep (base s k y i) a x)
    (d : ℕ) (e : d < 2) {c : Bool}
    (need : Pair ((Event.path k x).site (i+1+d)) (step ((Event.path k y).site (i+1+d)) c)) :
    a=.C ∧ d=s.b := by
  have u := descriptor s k y i a x h
  have g : generation s a ≤ 8 := by cases a <;> cases s <;> decide
  by_cases m : (Event.path k x).site (i+1+d)=(Event.path k y).site (i+1+d)
  · obtain ⟨w,z⟩ := Partial.returnCenter u (by omega) (by omega : d≤9) m
    obtain rfl := atRight s a z
    exact False.elim (childAway s k y i x h d w e m)
  have alt : AliasSite ((Event.path k x).site (i+1+d)) ((Event.path k y).site (i+1+d)) := by
    rcases need with b|b <;> exact aliasNeeded m b.symm
  rcases Partial.returnAlias u g alt with ⟨z,w⟩|q
  · obtain rfl := atRight s a w
    exact ⟨rfl,z.symm⟩
  omega
#print axioms priorCheck
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

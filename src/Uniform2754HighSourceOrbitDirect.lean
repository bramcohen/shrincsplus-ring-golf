import Uniform2754HighSourceOrbitNoReverse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ)

def touch (x : Ticket) (d : ℕ) :=
  ∃ c : Bool,Pair ((Event.path k x).site (i+1+d)) (step ((Event.path k y).site (i+1+d)) c)

def dates (x : Ticket) := (range 45).filter fun d =>
  2 ≤ d ∧ i+1+d ≤ 44 ∧ touch k y i x d

def contactAt (x : Ticket) (d : ↥(dates k y i x)) : Visit (base s k y i) where
  age := d.val
  site := (Event.path k x).site (i+1+d.val)
  admissible := by
    obtain ⟨a,b,⟨c,p⟩⟩ := (mem_filter.mp d.property).2
    exact (visit s k y i a b p).admissible

def allContacts (x : Ticket) := univ.image (contactAt s k y i x)

theorem realContacts (x : Ticket) :
    ∀ v ∈ allContacts s k y i x,v.met x := by
  intro v m
  obtain ⟨d,_,rfl⟩ := mem_image.mp m
  rfl

theorem included (x : Ticket) (a : Seat) (h : prep (base s k y i) a x)
    (d : ℕ) (prior : i+1+d ≤ 44) (hit : touch k y i x d)
    (outside : ¬(a=.C ∧ d=s.b)) :
    ∃ v ∈ allContacts s k y i x,v.age=d := by
  have l : 2≤d := by
    by_contra! e
    obtain ⟨c,p⟩ := hit
    exact outside (priorCheck s k y i a x h d e p)
  have m : d ∈ dates k y i x :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),l,prior,hit⟩
  exact ⟨_,mem_image_of_mem _ (mem_univ (⟨d,m⟩ : ↥(dates k y i x))),rfl⟩

theorem actualDelay (x : Ticket) (a : Seat) (h : prep (base s k y i) a x)
    (d : ℕ) (prior : i+1+d ≤ 44) (hit : touch k y i x d) :
    (a=.C ∧ d=s.b) ∨ (9≤d ∧ (a=.A ∨ 10≤d)) := by
  rcases Classical.em (a=.C ∧ d=s.b) with shared|shared
  · exact Or.inl shared
  obtain ⟨v,m,rfl⟩ := included s k y i x a h d prior hit shared
  exact Or.inr (earliest _ v.admissible a x ⟨h,realContacts s k y i x v m⟩)
#print axioms actualDelay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

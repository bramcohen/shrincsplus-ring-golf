import Uniform2754HighSourceOrbitNoReverse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 15000

section
open scoped Classical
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
end

variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ) {n : ℕ} {hn : 3 ≤ n} {hi : i<44}
    (x : Bucket 3) (b : Bucket n)

def eachVisit (lag : ℕ) (o : Owners (base s k y i) lag) :=
  ∀ j d, i+1+d≤44 → touch k y i (x j) d → ¬(realSeat j=.C ∧ d=s.b) →
    (o.plans j).rel.time.val ≤ i+1+d ∧
    ∀ z,o.future z → ∃ a,z j=some a ∧ ∀ m : Fin 47,m.val=i+1+d →
        a.site m=(Event.path k (x j)).site (i+1+d)

theorem physicalHistory (h : 0 < due s k y i hn hi b x) (cut : i≤42) (lag : ℕ) (l : lag ≤3) :
    ∃ o : Owners (base s k y i) lag, contacts o x ∧ eachVisit s k y i x lag o := by
  let V := fun j => allContacts s k y i (x j)
  obtain ⟨o,c,t,q⟩ := classifyStops s k y i x b h cut lag l V
    (fun j => realContacts s k y i (x j))
  refine ⟨o,c,?_⟩
  intro j d hi hit outside
  obtain ⟨v,m,rfl⟩ := included s k y i (x j) (realSeat j) (fixedInitial s k y i hn _ b x h j)
    d hi hit outside
  refine ⟨t j v m,?_⟩
  intro z hz
  obtain ⟨a,e,p⟩ := (q z).mp hz j v m
  refine ⟨a,e,?_⟩
  intro r hr
  rw [show r=⟨i+1+v.age,by omega⟩ from Fin.ext hr]
  exact p.trans (realContacts s k y i (x j) v m).symm
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

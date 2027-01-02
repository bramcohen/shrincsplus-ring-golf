import Alias29PinReuse
import Uniform2754HighSourceOrbitRealization
import Uniform2754HighSourceOrbitExposure
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 15000

section
set_option maxHeartbeats 2300000
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
set_option maxHeartbeats 2100000
section
set_option maxHeartbeats 2000000
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t d : ℕ} {r : Site}
    (P : Prefix s f k t)

theorem nonzero {F : Ticket → Prop} {x : Ticket} (h : pin k t d r F x) (j : ℕ) :
    0 < unitRate k t d r j F := by
  unfold unitRate
  rw [if_pos (show ∃ y,pin k t d r F y from ⟨x,h⟩)]
  positivity

theorem earliest (role : Role P d r) (z : Seat) (x : Ticket)
    (hit : pin k t d r (prep P z) x) : 9 ≤ d ∧ (z=.A ∨ 10 ≤ d) := by
  have w := (single P role).2
  unfold allowed at w
  by_cases a : d<9
  · rw [if_pos a] at w
    simp only [Prefix.weights,Prod.mk.injEq] at w
    cases z <;> simp only [prep,atSeat] at hit
    case A => exact False.elim ((nonzero hit s.a).ne w.1.symm)
    case B => exact False.elim ((nonzero hit 1).ne w.2.1.symm)
    case C => exact False.elim ((nonzero hit (s.b+1)).ne w.2.2.symm)
  refine ⟨by omega,?_⟩
  by_cases b : d=9
  · rw [if_neg a,if_pos b] at w
    simp only [Prefix.weights,Prod.mk_le_mk] at w
    cases z <;> simp only [prep,atSeat] at hit
    case A => exact Or.inl rfl
    case B => exact False.elim ((not_le_of_gt (nonzero hit 1)) w.2.1)
    case C => exact False.elim ((not_le_of_gt (nonzero hit (s.b+1))) w.2.2)
  exact Or.inr (by omega)

theorem noInitial (role : Role P d r) (z : Seat) (x : Ticket)
    (hit : pin k t d r (prep P z) x) (lag : ℕ) (h : lag ≤ 3) : lag+4 < d := by
  have a := (earliest P role z x hit).1
  omega
end

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {P : Prefix s f k t}
structure Visit (P : Prefix s f k t) where
  age : ℕ
  site : Site
  admissible : Role P age site

def Visit.met (v : Visit P) (x : Ticket) := (Event.path k x).site (t+v.age)=v.site
def Visit.slot (v : Visit P) (lag : ℕ) : Fin 4 :=
  if lag+12 ≤ v.age then 2 else if lag+8 ≤ v.age then 1 else 0

def Visit.plan (v : Visit P) : Plan t where
  stop := some (v.age,v.site)
  rel := ⟨⟨t+v.age,by have := v.admissible.hi;omega⟩,by have := v.admissible.lo;dsimp;omega⟩
  time := by intro d r e;simp only [Option.some.injEq,Prod.mk.injEq] at e;exact congrArg (t+·) e.1
  enough := Nat.add_le_add_left v.admissible.lo t

theorem Visit.ready (v : Visit P) (x : Ticket) (z : Seat) (h : prep P z x)
    (m : v.met x) (l : lag ≤ 3) : scheduled P lag (v.slot lag) v.plan.stop := by
  have age := noInitial P v.admissible z x ⟨h,m⟩ lag l
  change scheduled P lag (v.slot lag) (some (v.age,v.site))
  rw [scheduled]
  unfold slot
  split_ifs <;> refine ⟨by decide,?_,v.admissible⟩ <;> simp <;> omega

def Visit.honors (v : Visit P) (u : Option Trace) :=
  ∃ a,u=some a ∧ a.site ⟨t+v.age,by have := v.admissible.hi;omega⟩=v.site

theorem Visit.follows (v w : Visit P) (x : Ticket) (h : w.met x) (order : v.age ≤ w.age) :
    w.honors (shown k v.plan x) := by
  refine ⟨observe v.plan.rel k x,rfl,?_⟩
  change (Event.path k x).site (max (t+w.age) (t+v.age))=w.site
  rw [max_eq_left (Nat.add_le_add_left order t)]
  exact h

theorem firstVisit (V : Finset (Visit P)) (h : V.Nonempty) :
    ∃ v ∈ V,∀ w ∈ V,v.age ≤ w.age := exists_min_image V Visit.age h
end

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {P : Prefix s f k t}

def quiet (h : t ≤ 43) : Plan t where
  stop := none
  rel := ⟨⟨t+2,by omega⟩,by dsimp;omega⟩
  time := by simp
  enough := le_rfl

def complies (V : Finset (Visit P)) (b : Fin 4) (u : Plan t) (x : Ticket) :=
  scheduled P lag b u.stop ∧
  (∀ d r,u.stop=some (d,r) → (Event.path k x).site (t+d)=r) ∧
  (∀ w ∈ V,w.honors (shown k u x)) ∧
  (∀ w ∈ V,u.rel.time.val ≤ t+w.age)

theorem chooseVisit (h : t ≤ 43) (l : lag ≤ 3) (V : Finset (Visit P))
    (x : Ticket) (j : Seat) (a : prep P j x) (ok : ∀ v ∈ V,v.met x) :
    ∃ b u,complies (lag:=lag) V b u x := by
  by_cases m : V.Nonempty
  · obtain ⟨v,hv,early⟩ := firstVisit V m
    refine ⟨v.slot lag,v.plan,v.ready x j a (ok v hv) l,?_,
      fun w hw => v.follows w x (ok w hw) (early w hw),fun w hw => Nat.add_le_add_left (early w hw) t⟩
    intro d r e
    change some (v.age,v.site)=some (d,r) at e
    simp only [Option.some.injEq,Prod.mk.injEq] at e
    rw [←e.1,←e.2]
    exact ok v hv
  rw [not_nonempty_iff_eq_empty.mp m]
  exact ⟨3,quiet h,rfl,by simp [quiet],by simp,by simp⟩

theorem assignVisits (h : t ≤ 43) (l : lag ≤ 3)
    (V : Fin 3 → Finset (Visit P)) (x : Bucket 3)
    (a : ∀ j,prep P (realSeat j) (x j)) (ok : ∀ j,∀ v ∈ V j,v.met (x j)) :
    ∃ o : Owners P lag, o.holds x ∧
      (∀ j,∀ w ∈ V j,(o.plans j).rel.time.val ≤ t+w.age) ∧
      (∀ z,o.future z ↔ ∀ j,∀ v ∈ V j,v.honors (z j)) := by
  choose b u q using fun j => chooseVisit h l (V j) (x j) (realSeat j) (a j) (ok j)
  refine ⟨⟨b,u,fun j => (q j).1,fun z => ∀ j,∀ v ∈ V j,v.honors (z j)⟩,
    ⟨?_,fun j => (q j).2.2.1⟩,fun j => (q j).2.2.2,fun _ => Iff.rfl⟩
  intro j
  change atStop P (realSeat j) (u j).stop (x j)
  cases w : (u j).stop with
  | none => exact a j
  | some p =>
    obtain ⟨d,r⟩ := p
    exact ⟨a j,(q j).2.1 d r w⟩
end

variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ)

abbrev base := tight s (firstFrame k y i) k (i+1)

def visit {d : ℕ} {r : Site} {c : Bool} (lo : 2≤d) (hi : i+1+d≤44)
    (e : Pair r (step ((Event.path k y).site (i+1+d)) c)) :
    Visit (base s k y i) :=
  ⟨d,r,tightRole s _ k (i+1) lo hi (aimedRole s k y i d lo hi e).aim⟩

variable {n : ℕ} {hn : 3≤n} {hi : i<44} (x : Bucket 3) (b : Bucket n)

theorem classifyStops (h : 0 < due s k y i hn hi b x) (cut : i≤42) (lag : ℕ) (l : lag ≤3)
    (V : Fin 3 → Finset (Visit (base s k y i)))
    (seen : ∀ j,∀ v ∈ V j,v.met (x j)) :
    ∃ o : Owners (base s k y i) lag, contacts o x ∧
      (∀ j,∀ w ∈ V j,(o.plans j).rel.time.val ≤ i+1+w.age) ∧
      (∀ z,o.future z ↔ ∀ j,∀ v ∈ V j,v.honors (z j)) := by
  have a := fixedInitial s k y i hn hi b x h
  obtain ⟨o,p,v,w⟩ := assignVisits (by omega : i+1≤43) l V x a seen
  refine ⟨o,⟨?_,p.2⟩,v,w⟩
  intro j d r e
  have q := p.1 j
  rw [e] at q
  exact q.2
def slotFits (lag : ℕ) (u : Fin 4) : Stop → Prop
  | none => u.val=3
  | some (d,_) => u.val<3 ∧ lag+4*(u.val+1) ≤ d

def relabel {lag : ℕ} (o : Owners (base s k y i) lag) (B : Bands)
    (legal : ∀ j,slotFits lag (B j) (o.plans j).stop) : Owners (base s k y i) lag where
  labels := B
  plans := o.plans
  future := o.future
  legal := by
    intro j
    have p := o.legal j
    have r := legal j
    cases h : (o.plans j).stop with
    | none =>
      rw [h] at r
      exact r
    | some v =>
      obtain ⟨d,m⟩ := v
      rw [h,scheduled] at p
      rw [h,slotFits] at r
      exact ⟨r.1,r.2,p.2.2⟩

theorem reuse {lag : ℕ} (o : Owners (base s k y i) lag) (B : Bands)
    (legal : ∀ j,slotFits lag (B j) (o.plans j).stop) :
    contacts (relabel s k y i o B legal) x ↔ contacts o x := Iff.rfl
end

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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

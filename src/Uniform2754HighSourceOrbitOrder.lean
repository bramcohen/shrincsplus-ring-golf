import Uniform2754HighSourceOrbitAges
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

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
#print axioms Visit.ready
#print axioms Visit.follows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

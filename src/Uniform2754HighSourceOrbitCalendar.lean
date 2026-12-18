import Uniform2754HighSourceOrbitOrder
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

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
#print axioms assignVisits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

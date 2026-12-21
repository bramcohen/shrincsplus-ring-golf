import Uniform2754ChainLateProofTraceLanes
import Uniform2754ChainLateProofTraceTests

/-! A restarted lane must satisfy one of two geometric tests at a known date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
namespace StopCover.Projection
variable {n j : ℕ} {I : Type} {k : Fin 3} {p : Profile} {tag : Input n j → I}
    {t : Key n j I} {x y : Ticket} {i : Fin n}

def starts (k : Fin 3) (z : Trace n j) (x : Ticket) (i : Fin n) (y : Ticket) :=
  ∀ d : Fin (j+1), i ∈ (z d).2 →
    (d.val < j ∧ ∃ u, directObservation (Event.path k x) (Event.path k y) d.val u) ∨
    (1 < (z d).2.card ∧ ∃ e : Fin j, e.val+1 = d.val ∧
      (Event.path k y).site d.val ≠ Sibling (Event.path k x) e.val ∧
      ∃ u, Pair ((Event.path k y).site d.val) (Alias29.step (Sibling (Event.path k x) e.val) u))

theorem actualStarts {b : Bucket n} {a : Schedule n j} {r : Fin n → ℕ}
    (plan : admissibleStops k x b a r) : starts k (encode k x b a) x i (b i) := by
  intro d mem
  have log : Logged a i (d.val+1) := (mem_filter.mp mem).2.1
  generalize eq : d.val+1 = s at log
  cases log with
  | single e u h =>
    have obs := plan.1 e
    rw [h,positiveAt] at obs
    rw [show d.val = e.val by omega]
    exact .inl ⟨e.isLt,u,obs.1⟩
  | double e q u h own =>
    subst i
    have obs := plan.1 e
    rw [h,positiveAt] at obs
    have ed : e.val+1 = d.val := Nat.succ.inj eq.symm
    right
    refine ⟨?_,e,ed,?_⟩
    · change 1 < (restart k x b a d.val).card
      rw [←ed]
      exact pairSize plan e h
    · rw [←ed]
      exact ⟨(obs u).1,u,(obs u).2⟩

theorem laneStarts (hj : j < 44) (h : laneEvent k p tag t x i y) :
    starts k t.1 x i y := by
  obtain ⟨⟨v,b,z,s⟩,ok,rfl,hx,hy⟩ := h
  change realizes k v b p z s at ok
  change (draw k v).1 = (draw k x).1 at hx
  change (draw k (b i)).1 = (draw k y).1 at hy
  change starts k z x i y
  obtain ⟨a,plan,e⟩ := ok.2.2
  rw [←e]
  intro d mem
  have sx (l : ℕ) (hl : l < 44) : Sibling (Event.path k x) l = Sibling (Event.path k v) l := by
    unfold Sibling
    change Alias29.step _ (!(Event.turn x l)) = Alias29.step _ (!(Event.turn v l))
    rw [←drawSite k x l hl.le,←sameDir k x l hl,←hx,drawSite k v l hl.le,sameDir k v l hl]
  have sy (l : ℕ) (hl : l ≤ 44) : (Event.path k y).site l = (Event.path k (b i)).site l := by
    rw [←drawSite k y l hl,←hy,drawSite k (b i) l hl]
  have hd : d.val < 44 := by omega
  rcases actualStarts plan d mem with ⟨lt,u,h⟩ | ⟨big,c,ec,ne,u,pair⟩
  · refine .inl ⟨lt,u,?_⟩
    have dir : (Event.path k y).dir d.val = (Event.path k (b i)).dir d.val := by
      change Event.turn y d.val = Event.turn (b i) d.val
      rw [←sameDir k y _ hd,←hy,sameDir k (b i) _ hd]
    unfold directObservation
    rw [sy _ (Nat.succ_le_of_lt hd),sy _ hd.le,dir,sx _ hd]
    exact h
  · refine .inr ⟨big,c,ec,?_⟩
    rw [sy _ hd.le,sx _ (c.isLt.trans hj)]
    exact ⟨ne,u,pair⟩

theorem laneBound (hj : j < 44) :
    probability (laneEvent k p tag t x i) ≤
      probability (fun y => visits k t.1 x i y ∧ starts k t.1 x i y) :=
  probMono fun _ h => ⟨laneVisits hj h,laneStarts hj h⟩

#print axioms laneBound
end StopCover.Projection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

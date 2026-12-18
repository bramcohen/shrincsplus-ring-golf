import Uniform2754HighSourceOrbitCalendar
import Uniform2754HighSourceOrbitRealization
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 15000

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
#print axioms classifyStops
#print axioms reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

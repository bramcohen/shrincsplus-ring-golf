import Uniform2754HighSourceReentry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable {k : Fin 3} {n i m h : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}
    {rates : Fin n → ℚ} {A : Bucket n → Prop} {xs : List (Cover.Mark (Fin n))} {p : Tapes (Fin n)}

def returnPrice (xs : List (Cover.Mark (Fin n))) :=
  ∏ a ∈ owners xs, if returns xs a then 1/(2:ℚ)^(10-(heads xs a).i) else 1

theorem shortPrice (e : Cover.Complete (firstFrame k x i) p (i+1) h xs)
    (hh : h≤11) (short : h≤10 ∨ xs.length≤11) : returnPrice xs=1 := by
  apply prod_eq_one
  intro a _
  by_cases t : returns xs a
  · obtain ⟨_,u,v,_⟩ := returnInfo e hh a t
    omega
  exact if_neg t

theorem shapePrice (v : Description k n i m x H rates (owners xs) A)
    (e : Cover.Complete (firstFrame k x i) p (i+1) h xs)
    (hh : h≤11) (last : i+h≤46)
    (z : ∀ a ∈ owners xs, v.z a=heads xs a)
    (exposed : ∀ a ∈ owners xs, Exposed k (i+1+(heads xs a).i) (H a)) :
    probability (fun b : Bucket n => A b ∧ shape k (Event.path k x) i xs b) ≤
      probability (history H) * sizeFactor m *
      (∏ a ∈ owners xs, rates a * (degreeScale k.val (i+1)/2048)) * returnPrice xs := by
  have ok (a : Fin n) (ha : a∈owners xs) :
      legal (i+1+(v.z a).i) (laterStops p i xs a) := by
    rw [z a ha]
    exact stopsOK (w:=Event.path k x) (i:=i) e hh last a
  have bound := descriptionContinued v (laterStops p i xs)
    (fun a ha => by rw [z a ha];exact exposed a ha) ok
  have eq : (∏ a ∈ owners xs, chainPrice (i+1+(v.z a).i) (laterStops p i xs a)) =
      returnPrice xs := by
    apply prod_congr rfl
    intro a ha
    rw [z a ha,stopCost]
  rw [eq] at bound
  refine le_trans ?_ bound
  apply probMono
  exact fun b g => ⟨g.1,((shapeIff (w:=Event.path k x) (i:=i) k b e hh).mp g.2).2⟩

theorem physicalShapes (k : Fin 3) (n i h : ℕ) (x : Ticket) (a : Bucket n)
    (actual : whole i h k n a x) (hh : h≤11) :
    ∃ xs, Cover.Complete (firstFrame k x i) (Event.tapes k a) (i+1) h xs ∧
      3≤xs.length ∧ shape k (Event.path k x) i xs a := by
  obtain ⟨ys,e,length,_⟩ := chooseWhole k actual hh
  refine ⟨ys,e,length,?_⟩
  intro z m
  exact (Cover.Band.Trail.after _ e _ m).1.2.2.2
#print axioms shapePrice
#print axioms physicalShapes
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

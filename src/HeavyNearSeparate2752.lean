import HeavyNearLocal2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

variable (a : Bucket q) (r : Ticket) (l : Timeline) (f : Setting) (o : Labels l f q)
  (i : Fin q) (t : ℕ)

def Near :=
  (Event.path k (a i)).site t ≠ (Event.path k r).site t ∧
  (a i ∉ arrival k r t ∨ ∀ z : Fin 11, 4*z.val ≤ t → t < 4*z.val+4 →
    ∃ j, o z (.inr (.inr j)) = i)

theorem immediate (ne : (Event.path k (a i)).site t ≠ (Event.path k r).site t)
    (same : Event.turn (a i) t = Event.turn r t) : Near k a r l f o i t := by
  refine ⟨ne,.inl fun h => ?_⟩
  have h1 := (mem_filter.mp h).2.2
  rw [Path.follows,Path.follows] at h1
  have eq : Event.turn (a i) t = !Event.turn r t := (requiredSource ne h1).2
  rw [same] at eq
  cases e : Event.turn r t <;> simp [e] at eq

theorem compulsory_near (ne : (Event.path k (a i)).site t ≠ (Event.path k r).site t)
    (z : Fin 11) (j : Fin 4) (date : t = 4*z.val+j.val)
    (u : Fin (compulsory (f z))) (eq : o z (.inr (.inr u)) = i) :
    Near k a r l f o i t := by
  refine ⟨ne,.inr fun w lo hi => ?_⟩
  have h : w = z := Fin.ext (by omega)
  subst w
  exact ⟨u,eq⟩

theorem separate (v : Data) (b : Fin 11 → Read.Word) (x : History l f)
    (ok : ∀ z, (x z).2 ∈ pool v k z (l z) (f z) (b z))
    (obs : ∀ z u, Observed k a r z (o z u) (b z) ((x z).2 u))
    (h : Near k a r l f o i t) (p : Requests l f b x) :
    coordinate l f b x o p ≠ (i,t) := by
  obtain ⟨z,u,j⟩ := p
  intro eq
  obtain ⟨hi,ht⟩ := Prod.mk.inj eq
  change o z u = i at hi
  change 4*z.val+j.val.val = t at ht
  subst i
  subst t
  rcases classify k v z (l z) (f z) (b z) (x z) u a r (o z u) (ok z)
      (obs z u) j.val j.property with ⟨e,_⟩ | ⟨e,mem,_⟩
  · exact h.1 e
  rcases h.2 with no | forced
  · exact no mem
  obtain ⟨d,hd⟩ := forced z (by omega) (by omega)
  have hu := (o z).injective hd
  rw [← hu] at e
  simp [ordinary] at e

end Target.Owners

#print axioms Target.Owners.immediate
#print axioms Target.Owners.compulsory_near
#print axioms Target.Owners.separate
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook

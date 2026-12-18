import Uniform2754SmallPinRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
open Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
set_option Elab.async false
variable {f : FrameOf} {p a : Contacts.Path} {t h : ℕ}
variable {u v : ℕ → ℕ}
theorem miss (e : ¬Offer p a v u t) (center : a.site t=p.site t) :
    a.site (t+1)=p.site (t+1) ∧ u t < v t := by
  have same : a.dir t = p.dir t := by
    by_contra bad
    have opposite : a.dir t = !(p.dir t) := by
      cases f : a.dir t <;> cases g : p.dir t <;> simp_all
    apply e
    left
    rw [a.follows,center,opposite];rfl
  constructor
  · rw [a.follows,p.follows,center,same]
  by_contra! le
  apply e
  right
  exact ⟨by unfold Sibling;rw [center,same],le⟩

variable {k : Fin 3} {n j : ℕ} {r : Ticket} {A : Bucket n}
def supplies (k : Fin 3) (A : Bucket n) (r : Ticket) (t : ℕ) (i : Fin n) :=
  Offer (Event.path k r) (Event.path k (A i)) (Event.digits r) (Event.digits (A i)) t

theorem directIff :
    Direct (Event.tapes k A) (Event.path k r) (Event.digits ∘ A) (Event.digits r) t ↔
    ∃ i, supplies k A r t i := by
  constructor
  · rintro (⟨i,z⟩|⟨i,z⟩)
    · exact ⟨i,Or.inl z⟩
    · exact ⟨i,Or.inr z⟩
  rintro ⟨i,z|z⟩
  · exact Or.inl ⟨i,z⟩
  · exact Or.inr ⟨i,z⟩

theorem firstRank
    (first : First (Event.tapes k A) (Event.path k r) (Event.digits ∘ A) (Event.digits r) j)
    (i : Fin n) (center : (Event.path k (A i)).site j=(Event.path k r).site j) :
    (Event.path k (A i)).site (j+1)=(Event.path k r).site (j+1) ∧
    Event.digits (A i) j < Event.digits r j :=
  miss (fun z => first.2.1 (directIff.mpr ⟨i,z⟩)) center
#print axioms firstRank
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow

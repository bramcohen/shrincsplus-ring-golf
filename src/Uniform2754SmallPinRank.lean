import Uniform2754SmallPinRepeat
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
def Offer (p a : Contacts.Path) (v u : ℕ → ℕ) (t : ℕ) :=
  a.site (t+1) = Sibling p t ∨
    (Sibling a t = Sibling p t ∧ v t ≤ u t)

theorem available (e : Offer p a v u t) : Pair (a.site t) (Sibling p t) := by
  rcases e with e|⟨e,_⟩
  · rw [←e,a.follows]
    exact pairStep _ _
  · rw [←e];exact pairStep _ _

theorem rankOfStay (e : Offer p a v u t) (stay : a.site (t+1) = p.site (t+1)) :
    v t ≤ u t := by
  rcases e with e|⟨_,q⟩
  · rw [stay,p.follows] at e
    have w := stepChoice e
    cases d : p.dir t <;> simp [d] at w
  exact q

theorem interval {s : ℕ} (e : Offer p a v u t) (last : Offer p a v u s)
    (lt : t < s) (sm : s ≤ t+9) :
    (∀ i, t ≤ i → i ≤ s → a.site i = p.site i) ∧
    (∀ i, t ≤ i → i < s → Offer p a v u i → v i ≤ u i) := by
  let d := s-(t+1)
  have eq : t+1+d=s := by omega
  have hit : CanUse p a (t+1) d := by
    unfold CanUse
    rw [eq]
    rcases available last with l|l
    · exact ⟨false,!(p.dir s),l.symm⟩
    · exact ⟨true,!(p.dir s),l.symm⟩
  obtain ⟨root,run⟩ := repeatHit (available e) (by omega) hit
  have all : ∀ i, t ≤ i → i ≤ s → a.site i = p.site i := by
    intro i l r
    by_cases h : i=t
    · rwa [h]
    simpa only [show t+1+(i-(t+1))=i by omega] using run (i-(t+1)) (by omega)
  exact ⟨all, fun i l r b => rankOfStay b (all (i+1) (by omega) r)⟩
#print axioms interval
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow

import Uniform2754TransportBottomDriverRecognize
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

variable {K A S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (x : K × Coord → Label) (p : PublicRun (K × Coord) S)
    (real : ℕ → S × (K × Coord → Bool)) (n : ℕ)

/-- Local coupling restricted to this channel. While states coincide, the
transition agrees whenever all matching middle entries can be recognized.
The hypothesis says nothing about behavior after the first divergence. -/
def Aligned :=
  real 0 = p.run x 0 ∧
  ∀ i : Fin n, real i.val = p.run x i.val →
    let s := real i.val
    (∀ o, examined a o → middle o → p.request s.1 = (w.build a u).keys x (w.read o) →
      w.Recognized a u s.2 (PublicRun.visible x s.2) (p.request s.1) o) →
    real (i.val+1) = p.step x s

theorem departed (ok : w.Aligned a u x p real n) (diff : real n ≠ p.run x n) :
    ∃ i : Fin n, Action.Clash w (p.action i.val) a u x := by
  obtain ⟨i,same,step⟩ := p.first_difference x real ok.1 n diff
  refine ⟨i,?_⟩
  by_contra none
  apply step
  apply ok.2 i same
  intro o seen mid eq
  rw [recognized_iff]
  refine ⟨seen,mid,?_,eq.symm⟩
  cases h : w.firstMissing a u (real i.val).2 (w.read o) with
  | none => rfl
  | some j =>
    rw [same] at h eq
    exfalso
    exact none ⟨o,seen,eq,by change (w.firstMissing a u (p.run x i.val).2 (w.read o)).isSome; rw [h]; rfl⟩

namespace Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
variable (m : Width) (pos : Place) (sk : Answer)
    (policy : EnvironmentData → Uniform2754.Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
    (program : Program m S) (path : Table → ℕ → S × (Owner m × Coord → Bool))

def Departure (n : ℕ) (T : Table) : Prop :=
  ∃ out, ∃ h : Success m pos sk policy T fuel out,
    let w := physicalLayout m pos
    let a := menusAt m pos sk policy T fuel out h
    let u := studyAt m pos sk policy T fuel out h again fs
    let t := w.build a u
    let machine := program (evidence policy T) out t.excluded
    w.Aligned a u (original t) machine (path T) n ∧ path T n ≠ machine.run (original t) n

private theorem filtered {I : Type} (s : Finset I) (P Q : I → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ i, P i → Q i) :
    (s.filter P).card ≤ (s.filter Q).card := by
  apply card_le_card
  intro i hi
  rw [mem_filter] at hi ⊢
  exact ⟨hi.1,h i hi.2⟩

set_option linter.constructorNameAsVariable false in
theorem departure_bound :
    (((successes m pos sk policy fuel).filter
      (Departure m pos sk policy fuel again fs program path n)).card : ℚ) ≤
      (n * Menu.f) * (successes m pos sk policy fuel).card := by
  apply le_trans _ (public_bound m pos sk policy fuel again fs program n)
  apply Nat.cast_le.mpr
  apply filtered
  intro T ht
  obtain ⟨out,h,ok,diff⟩ := ht
  refine ⟨out,h,?_⟩
  exact departed _ _ _ _ _ _ _ ok diff

#print axioms departure_bound
end Bottom.Active
end
end Uniform2754.Menu.Transport.QueueSite.Layout

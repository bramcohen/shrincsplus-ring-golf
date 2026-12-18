import Uniform2754TransportJoint
namespace Uniform2754.Menu.Transport
open Finset Fintype
open scoped Classical
noncomputable section
variable {D Ω : Type} [Fintype D] [DecidableEq D] (E : D → Finset Label)

/-- For one fixed choice of the other coordinates, express the released
history as a typed memo replay. The queue may choose a different examined
prefix on a different seed. -/
def LocalReplay (p : (D → Label) → Ω → Prop) : Prop :=
  ∀ i x, x ∈ box E → ∀ w : Ω,
    ∃ (A J S : Type) (_ : DecidableEq A) (a : Site A Label) (d : ℕ)
      (ctrl : Unit → Control (Request a J) S) (start : Unit → S) (n : Unit → ℕ)
      (observe : Unit → S × List (Request a J) → Prop)
      (release : Unit → Request a J → Option Label ⊕ ↥a.seen),
      d ≤ 7 ∧ E i = a.rivals d ∧
      ∀ y ∈ box E, (∀ j, j ≠ i → x j = y j) →
        (p y w ↔ (single a d ctrl start n observe (fun _ => 1) release).released (y i) ())

theorem replay_invariant {p : (D → Label) → Ω → Prop} (h : LocalReplay E p) :
    Invariant E p := by
  intro i x y hx hy eq w
  obtain ⟨A,J,S,inst,a,d,ctrl,start,n,obs,release,hd,r,model⟩ := h i x hx w
  have avoid (z : D → Label) (hz : z ∈ box E) : z i ∉ a.rivals d := by
    simp only [box,mem_piFinset,allowed,mem_sdiff] at hz
    rw [←r]
    exact (hz i).2
  have ha := avoid x hx
  have hb := avoid y hy
  exact (model x hx (fun _ _ => rfl)).trans
    ((Experiment.stable_release _ (single_stable a hd ctrl start n obs (fun _ => 1) release)
        ha hb ()).trans (model y hy eq).symm)

theorem replay_joint [Fintype Ω] {p : (D → Label) → Ω → Prop} (h : LocalReplay E p)
    (wt : Ω → ℚ) {x : D → Label} (hx : x ∈ box E)
    (hp : 0 < ∑ y ∈ box E, prior y * rest p wt y) :
    prior x * rest p wt x / (∑ y ∈ box E, prior y * rest p wt y) =
      ∏ i, mass (x i) / norm (E i) :=
  joint E (replay_invariant E h) wt hx hp
#print axioms replay_joint
end
end Uniform2754.Menu.Transport

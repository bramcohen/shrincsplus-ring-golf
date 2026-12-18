import Mathlib.Data.Fintype.BigOperators
import Uniform2754TransportReplay
namespace Uniform2754.Menu.Transport
open Finset Fintype
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {D Ω : Type} [Fintype D] [DecidableEq D]

def project (z : D → Answer) : D → Label := fun i => label (z i)

theorem raw_prior (x : D → Label) :
    ((univ.filter fun z : D → Answer => project z = x).card : ℚ) /
      Fintype.card (D → Answer) = prior x := by
  have e : (univ.filter fun z : D → Answer => project z = x) =
      piFinset (fun i => fiber (x i)) := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_piFinset,fiber,project,funext_iff]
  rw [e,Fintype.card_piFinset,Fintype.card_fun]
  simp only [prior,mass,prod_div_distrib,prod_const,card_univ,Nat.cast_prod,
    Answer,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

variable [Fintype Ω]
def observed (p : (D → Answer) → Ω → Prop) (wt : Ω → ℚ) (x : D → Label) : ℚ :=
  (∑ z ∈ univ.filter (fun z : D → Answer => project z = x),
    ∑ w, if p z w then wt w else 0) / Fintype.card (D → Answer)

theorem observed_eq {p : (D → Answer) → Ω → Prop} {r : (D → Label) → Ω → Prop}
    (h : ∀ z w, p z w ↔ r (project z) w) (wt : Ω → ℚ) (x : D → Label) :
    observed p wt x = prior x * rest r wt x := by
  rw [←raw_prior,div_mul_eq_mul_div]
  unfold observed
  congr 1
  rw [← nsmul_eq_mul,←sum_const]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [rest,h,(mem_filter.mp hz).2]

theorem observed_joint (E : D → Finset Label)
    {p : (D → Answer) → Ω → Prop} {r : (D → Label) → Ω → Prop}
    (h : ∀ z w, p z w ↔ r (project z) w) (hr : LocalReplay E r)
    (wt : Ω → ℚ) {x : D → Label} (hx : x ∈ box E)
    (hp : 0 < ∑ y ∈ box E, observed p wt y) :
    observed p wt x / (∑ y ∈ box E, observed p wt y) =
      ∏ i, mass (x i) / norm (E i) := by
  simp only [observed_eq h] at hp ⊢
  exact replay_joint E hr wt hx hp

def allObserved (p : (D → Answer) → Ω → Prop) (wt : Ω → ℚ) : ℚ :=
  (∑ z, ∑ w, if p z w then wt w else 0) / Fintype.card (D → Answer)

theorem raw_invariant (E : D → Finset Label)
    {p : (D → Answer) → Ω → Prop} {r : (D → Label) → Ω → Prop}
    (h : ∀ z w, p z w ↔ r (project z) w) (hr : Invariant E r)
    (adm : ∀ z w, p z w → project z ∈ box E)
    (wt : Ω → ℚ) {x : D → Label} (hx : x ∈ box E)
    (hp : 0 < allObserved p wt) :
    observed p wt x / allObserved p wt =
      ∏ i, mass (x i) / norm (E i) := by
  have eq : allObserved p wt = ∑ y ∈ box E, observed p wt y := by
    unfold allObserved observed
    rw [← Finset.sum_div]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to
      (show ∀ z ∈ (univ : Finset (D → Answer)), project z ∈ univ from fun z _ => mem_univ _)
      (fun z => ∑ w, if p z w then wt w else (0 : ℚ))]
    symm
    apply Finset.sum_subset (subset_univ _)
    intro y _ hn
    apply Finset.sum_eq_zero
    intro z hz
    apply Finset.sum_eq_zero
    intro w _
    exact if_neg (fun hzw => hn ((mem_filter.mp hz).2 ▸ adm z w hzw))
  rw [eq] at hp ⊢
  simp only [observed_eq h] at hp ⊢
  exact joint E hr wt hx hp

theorem raw_joint (E : D → Finset Label)
    {p : (D → Answer) → Ω → Prop} {r : (D → Label) → Ω → Prop}
    (h : ∀ z w, p z w ↔ r (project z) w) (hr : LocalReplay E r)
    (adm : ∀ z w, p z w → project z ∈ box E)
    (wt : Ω → ℚ) {x : D → Label} (hx : x ∈ box E)
    (hp : 0 < allObserved p wt) :
    observed p wt x / allObserved p wt =
      ∏ i, mass (x i) / norm (E i) := by
  exact raw_invariant E h (replay_invariant E hr) adm wt hx hp

#print axioms raw_joint
end
end Uniform2754.Menu.Transport

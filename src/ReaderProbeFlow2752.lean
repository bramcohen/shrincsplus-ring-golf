import ReaderProbeMass2752

/-! See ProbeFlow2752. -/
namespace Uniform2754.Menu.Transport.Probe
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550

variable {Y D : Type} [Fintype Y] [Fintype D] [DecidableEq D]

def CanMove (a b : Y → ℚ) (S T : Finset Y) : Prop :=
  ∃ F : Y → Y → ℚ, (∀ i j, 0 ≤ F i j) ∧
    (∀ i ∈ S, ∑ j, F i j = a i) ∧ (∀ j, ∑ i, F i j ≤ b j) ∧
    ∀ i ∈ S, ∀ j, 0 < F i j → j ∈ T

theorem CanMove.bound {a b : Y → ℚ} {S T : Finset Y} (h : CanMove a b S T) :
    ∑ i ∈ S, a i ≤ ∑ j ∈ T, b j := by
  obtain ⟨F,pos,rows,cols,support⟩ := h
  calc
    _ = ∑ i ∈ S, ∑ j ∈ T, F i j := by
      apply sum_congr rfl
      intro i hi
      rw [← rows i hi]
      symm
      apply Finset.sum_subset (subset_univ _)
      intro j _ outside
      exact le_antisymm (le_of_not_gt fun gt => outside (support i hi j gt)) (pos i j)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply sum_le_sum
      intro j _
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun i _ _ => pos i j)).trans (cols j)

def requests (r : Y → Option (D × Label)) (j : D) (u : Label) :=
  univ.filter fun i => r i = some (j,u)

def part (a : Y → ℚ) (r : Y → Option (D × Label)) (j : D) (u : Label) :=
  ∑ i ∈ requests r j u, a i

def winningMass (x : D → Label) (c : ℚ) : Option (D × Label) → ℚ
  | none => 0
  | some (j,u) => if u = x j then c else 0

theorem winningPart (x : D → Label) (a : Y → ℚ) (r : Y → Option (D × Label)) :
    (∑ j, part a r j (x j)) = ∑ i, winningMass x (a i) (r i) := by
  simp only [part,requests,sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  cases e : r i with
  | none => simp [winningMass]
  | some pair =>
    obtain ⟨j,u⟩ := pair
    rw [sum_eq_single j]
    · simp [winningMass]
    · intro k _ ne
      simp [Ne.symm ne]
    · simp

theorem livePart (a : Y → ℚ) (r : Y → Option (D × Label)) :
    (∑ j, ∑ u, part a r j u) = ∑ i, if (r i).isSome then a i else 0 := by
  simp only [part,requests,sum_filter]
  have inner (j : D) :
      (∑ u, ∑ i, if r i = some (j,u) then a i else 0) =
      ∑ i, ∑ u, if r i = some (j,u) then a i else 0 := Finset.sum_comm
  simp only [inner]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  cases e : r i with
  | none => simp
  | some pair =>
    obtain ⟨j,u⟩ := pair
    rw [sum_eq_single j]
    · simp
    · intro k _ ne
      simp [Ne.symm ne]
    · simp

theorem flow_average (E : D → Finset Label) (small : ∀ j, (E j).card ≤ 24)
    (K : (D → Label) → Y → ℚ) (r : (D → Label) → Y → Option (D × Label))
    (pos : ∀ x ∈ box E, ∀ i, 0 ≤ K x i)
    (flow : ∀ x ∈ box E, ∀ j u, u ∈ allowed E j →
      let y := Function.update x j u
      CanMove (K x) (K y) (requests (r x) j (x j)) (requests (r y) j (x j))) :
    (∑ x ∈ box E, weight E x * ∑ i, winningMass x (K x i) (r x i)) ≤
      (∑ x ∈ box E, weight E x * ∑ i, if (r x i).isSome then K x i else 0) * ceiling := by
  have bound := mass_average E small (fun x => part (K x) (r x))
    (fun x hx _ _ => sum_nonneg (fun i _ => pos x hx i))
    (fun x hx j u hu => (flow x hx j u hu).bound)
  simpa only [winningPart,livePart] using bound

#print axioms CanMove.bound
#print axioms winningPart
#print axioms livePart
#print axioms flow_average
end
end Uniform2754.Menu.Transport.Probe

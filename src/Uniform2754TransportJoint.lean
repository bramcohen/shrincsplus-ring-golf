import Uniform2754TransportSite
namespace Uniform2754.Menu.Transport
open Finset Fintype
open scoped Classical
noncomputable section
variable {D Ω : Type} [Fintype D] [DecidableEq D] (E : D → Finset Label)

def allowed (i : D) : Finset Label := univ \ E i
def box := piFinset (allowed E)

def Invariant (p : (D → Label) → Ω → Prop) : Prop :=
  ∀ i x y, x ∈ box E → y ∈ box E → (∀ j, j ≠ i → x j = y j) →
    ∀ w, p x w ↔ p y w

private theorem pick {β : Type} {s : Finset β} {x y : β} (hx : x ∈ s) (hy : y ∈ s)
    (P : Prop) [Decidable P] : (if P then y else x) ∈ s := by
  split <;> assumption

private theorem moves {β : Type} (L : D → Finset β) {p : (D → β) → Ω → Prop}
    (h : ∀ i x y, x ∈ piFinset L → y ∈ piFinset L → (∀ j, j ≠ i → x j = y j) →
      ∀ w, p x w ↔ p y w)
    {x y : D → β} (hx : x ∈ piFinset L) (hy : y ∈ piFinset L) (w : Ω) :
    p x w ↔ p y w := by
  let edit (s : Finset D) := fun j => if j ∈ s then y j else x j
  have valid (s : Finset D) : edit s ∈ piFinset L := by
    apply mem_piFinset.mpr
    intro j
    exact pick (mem_piFinset.mp hx j) (mem_piFinset.mp hy j) (j ∈ s)
  have claim (s : Finset D) : p x w ↔ p (edit s) w := by
    induction s using Finset.induction_on with
    | empty => simp [edit]
    | @insert i s _ ih =>
      exact ih.trans (h i _ _ (valid s) (valid (insert i s))
        (fun j hj => by simp [edit,hj]) w)
  simpa [edit] using claim univ

theorem all_moves {p : (D → Label) → Ω → Prop} (h : Invariant E p)
    {x y : D → Label} (hx : x ∈ box E) (hy : y ∈ box E) (w : Ω) :
    p x w ↔ p y w := by
  exact moves (allowed E) (p:=p) h hx hy w

variable [Fintype Ω]
def prior (x : D → Label) := ∏ i, mass (x i)
def rest (p : (D → Label) → Ω → Prop) (wt : Ω → ℚ) (x : D → Label) :=
  ∑ w, if p x w then wt w else 0

theorem normalizer {p : (D → Label) → Ω → Prop} (h : Invariant E p) (wt : Ω → ℚ)
    {x : D → Label} (hx : x ∈ box E) :
    (∑ y ∈ box E, prior y * rest p wt y) = (∏ i, norm (E i)) * rest p wt x := by
  have eq : (∏ i, norm (E i)) = ∑ y ∈ box E, prior y :=
    prod_univ_sum (allowed E) (fun _ v => mass v)
  rw [eq,sum_mul]
  apply sum_congr rfl
  intro y hy
  congr 1
  unfold rest
  apply sum_congr rfl
  intro w _
  simp only [all_moves E h hy hx w]

theorem joint {p : (D → Label) → Ω → Prop} (h : Invariant E p) (wt : Ω → ℚ)
    {x : D → Label} (hx : x ∈ box E)
    (hp : 0 < ∑ y ∈ box E, prior y * rest p wt y) :
    prior x * rest p wt x / (∑ y ∈ box E, prior y * rest p wt y) =
      ∏ i, mass (x i) / norm (E i) := by
  rw [normalizer E h wt hx] at hp ⊢
  have hn : rest p wt x ≠ 0 := right_ne_zero_of_mul hp.ne'
  rw [mul_div_mul_right _ _ hn,prod_div_distrib]
  rfl
#print axioms all_moves
#print axioms joint
end
end Uniform2754.Menu.Transport

import Uniform2754TransportSeparate
namespace Uniform2754.Menu.Transport.Slice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 550
variable {D I S : Type} [Fintype D] [DecidableEq D] (z : Slice D I S)

/-- A read's physical key depends only on earlier answers and public data. -/
def Causal : Prop :=
  ∀ x ∈ box z.t.excluded, ∀ y ∈ box z.t.excluded,
    ∀ pre i post, (z.t.trace z.anchor).2 = pre ++ i :: post →
      (∀ r ∈ pre, evalTag x (z.tag r) = evalTag y (z.tag r)) →
      z.t.cell x i = z.t.cell y i

private theorem advance {A : Type} {xs : List A} (p : A → Prop)
    (h : ∀ pre i post, xs = pre ++ i :: post → (∀ r ∈ pre, p r) → p i) :
    ∀ i ∈ xs, p i := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    have hj := h [] j js rfl (by simp)
    have tail : ∀ i ∈ js, p i := by
      apply ih
      intro pre i post e hh
      apply h (j :: pre) i post (by simp [e])
      simpa using And.intro hj hh
    simpa using And.intro hj tail

theorem diff (order : z.Causal) {x y : D → Label} (hx : x ∈ box z.t.excluded)
    (hy : y ∈ box z.t.excluded) (ne : x ≠ y) : z.conflict x z y := by
  by_contra h
  have eq : ∀ i ∈ (z.t.trace z.anchor).2, evalTag x (z.tag i) = evalTag y (z.tag i) := by
    apply advance
    intro pre i post e agree
    have hi : i ∈ (z.t.trace z.anchor).2 := by rw [e]; simp
    exact of_not_not (fun d => h ⟨i,hi,i,hi,order x hx y hy pre i post e agree,d⟩)
  apply ne
  funext j
  have hj : Sum.inr j ∈ ((z.t.trace z.anchor).2.map z.tag) :=
    z.layout.mem_iff.mpr (by simp)
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hj
  have same := eq i hi
  rw [he] at same
  exact same

theorem apart (order : z.Causal) :
    Set.PairwiseDisjoint (↑(box z.t.excluded)) z.cells := by
  intro x hx y hy ne
  exact z.separate hx hy (z.diff order hx hy ne)

#print axioms apart
end
end Uniform2754.Menu.Transport.Slice

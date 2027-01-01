import Uniform2752InteriorParamRows

/-! # Empty-support `TokenSlice` constructor and `splitDraw` fiber dispatch (`6.2.2.5.4.1`)

Implements the empty-support base case of `InteriorStringFibre2752.md §3`:
* `TokenSlice.of_zero`: proves `TokenSlice k f cost` unconditionally for any zero draw `f`
  and any `0 ≤ cost`, using `Model Empty Empty`, `W = ∅`, `common = 0`, and `cap = 1`.
* `splitDraw_eq_zero_of_no_witness`: if no `(t, a, r)` with `t ∈ members F c u`, `code t a r = z`,
  `pair t a r = x`, `F.mass t a r ≠ 0` exists, then `splitDraw F c u code pair z x = 0`.
* `TokenSlice.of_splitDraw_empty`: discharges `Quoted.price` automatically on every empty fiber.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch RootElim InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

private def emptyModel : Model Empty Empty where
  root := Empty.elim
  Y := ∅
  Mon := Empty.elim
  κ := Empty.elim
  δ := Empty.elim
  a := Empty.elim
  B := 2048

private theorem emptyModel_hyp : emptyModel.Hyp Empty.elim Empty.elim where
  B0 := by norm_num [emptyModel]
  κ0 t := Empty.elim t
  δ0 x := Empty.elim x
  a0 x := Empty.elim x
  Y0 y hy := absurd hy (notMem_empty y)
  mon t := Empty.elim t
  sel t := Empty.elim t

private def emptyHistories : emptyModel.Histories ∅ Empty Unit where
  W := ∅
  plan x := Empty.elim x
  src x := Empty.elim x
  base x := Empty.elim x
  pos x hx := absurd hx (notMem_empty x)
  label x := Empty.elim x
  unique x hx := absurd hx (notMem_empty x)

private def emptyGeometry : emptyHistories.Geometry Empty.elim where
  den := rfl
  rank _ x := Empty.elim x
  inj _ _ x := Empty.elim x
  last _ _ z := Empty.elim z.val.1
  site _ _ y := Empty.elim y

private theorem emptyModel_total_le : emptyModel.total ∅ Empty.elim ≤ 1 := by
  unfold Model.total
  have hsub : (univ.filter (emptyModel.ok ∅) : Finset (Empty → Conf Empty)) ⊆ {Empty.elim} := by
    intro c _
    rw [mem_singleton]
    funext t
    exact Empty.elim t
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => ?_).trans ?_
  · unfold Model.weight
    simp [emptyModel, Model.U]
  · rw [Finset.sum_singleton]
    unfold Model.weight
    simp [emptyModel, Model.U]

/-- **Empty-support `TokenSlice` (`InteriorStringFibre2752.md §3`):**
any zero draw `f` satisfies `TokenSlice k f cost` for every `0 ≤ cost`. -/
theorem TokenSlice.of_zero {k : Fin 3} {q : ℕ} {f : Draw q} {cost : ℚ}
    (hf : ∀ a r, f a r = 0) (hcost : 0 ≤ cost) :
    TokenSlice k f cost :=
  .ofRecords (M := emptyModel) (I := ∅) (H := Empty.elim) (P := Empty.elim) (b := Empty.elim)
    emptyHistories () Empty.elim Empty.elim 0 1 le_rfl
    (fun a r => by simp [hf, emptyHistories])
    (fun x hx => absurd hx (notMem_empty x))
    emptyModel_hyp (fun y => Empty.elim y) emptyGeometry
    (fun x hx => absurd hx (notMem_empty x))
    emptyModel_total_le (by simpa using hcost)

theorem splitDraw_eq_zero_of_no_witness {k : Fin 3} {q : ℕ} {F : Family k q} {c : Case}
    {u : Program.Trace State 11} {B : Fin 11 → Type} [∀ i, Fintype (B i)] {Y : Type}
    (code : Desc k q → Bucket q → Ticket → ∀ i, B i)
    (pair : Desc k q → Bucket q → Ticket → Y)
    (z : ∀ i, B i) (x : Y)
    (hnone : ¬ ∃ (t : Desc k q) (a : Bucket q) (r : Ticket),
      t ∈ members F c u ∧ code t a r = z ∧ pair t a r = x ∧ F.mass t a r ≠ 0) :
    ∀ a r, splitDraw F c u code pair z x a r = 0 := by
  intro a r
  unfold splitDraw
  apply Finset.sum_eq_zero
  intro t ht
  simp only [mem_filter] at ht
  exact absurd ⟨t, a, r, ht.1.1, ht.1.2.1, ht.2, ht.1.2.2⟩ hnone

theorem TokenSlice.of_splitDraw_empty {k : Fin 3} {q : ℕ} {F : Family k q} {c : Case}
    {u : Program.Trace State 11} {B : Fin 11 → Type} [∀ i, Fintype (B i)] {Y : Type}
    (code : Desc k q → Bucket q → Ticket → ∀ i, B i)
    (pair : Desc k q → Bucket q → Ticket → Y)
    (z : ∀ i, B i) (x : Y) (bound : ℚ) (hbound : 0 ≤ bound)
    (hnone : ¬ ∃ (t : Desc k q) (a : Bucket q) (r : Ticket),
      t ∈ members F c u ∧ code t a r = z ∧ pair t a r = x ∧ F.mass t a r ≠ 0) :
    ∃ cost, TokenSlice k (splitDraw F c u code pair z x) cost ∧ cost ≤ bound :=
  ⟨0, TokenSlice.of_zero (splitDraw_eq_zero_of_no_witness code pair z x hnone) le_rfl, hbound⟩

#print axioms TokenSlice.of_zero
#print axioms splitDraw_eq_zero_of_no_witness
#print axioms TokenSlice.of_splitDraw_empty
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

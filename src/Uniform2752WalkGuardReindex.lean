import Uniform2752WalkGuardInputTerm

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2 of the note Uniform2754WorkerThreeWalkGuard: each term `(n,t,h)` of an output row
`(l,i,g,F,G)` is charged to the input row `(l-n,i,g+t,F,G+h)`, and each input row with its
`(n,t,h)` is charged at most once (`reindex_le`). The valid rows are `rowsAt q`, the steps
`stepsAt q`; a term with `G+h > 1` is dropped (its feed is zero), so the charge is only made when
`G+h ≤ 1`. -/
namespace WarmCore.Intake.Light
open Finset

/-- Rows `(k,i,g,F,G)` with `k+i+g ≤ q`, `F ≤ min i 1`, `G ≤ min g 1`. -/
def rowsAt (q : Nat) : Finset (Nat × Nat × Nat × Nat × Nat) :=
  (range (q+1) ×ˢ range (q+1) ×ˢ range (q+1) ×ˢ range 2 ×ˢ range 2).filter
    fun o => o.1 + o.2.1 + o.2.2.1 ≤ q ∧ o.2.2.2.1 ≤ o.2.1 ∧ o.2.2.2.2 ≤ o.2.2.1

/-- Steps `(n,t,h)` with `t ≤ n` and `h ≤ min t 1`. -/
def stepsAt (q : Nat) : Finset (Nat × Nat × Nat) :=
  (range (q+1) ×ˢ range (q+1) ×ˢ range 2).filter fun s => s.2.1 ≤ s.1 ∧ s.2.2 ≤ s.2.1

theorem sum_le_of_injOn {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β) (φ : α → β)
    (hinj : Set.InjOn φ S) (hmap : ∀ x ∈ S, φ x ∈ T) (f : α → Nat) (g : β → Nat)
    (h : ∀ x ∈ S, f x ≤ g (φ x)) : ∑ x ∈ S, f x ≤ ∑ y ∈ T, g y := by
  calc ∑ x ∈ S, f x ≤ ∑ x ∈ S, g (φ x) := Finset.sum_le_sum h
    _ = ∑ y ∈ S.image φ, g y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ T, g y :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmap)

theorem reindex_le (q : Nat) (T : (Nat × Nat × Nat × Nat × Nat) → (Nat × Nat × Nat) → Nat) :
    ∑ x ∈ (rowsAt q ×ˢ stepsAt q).filter
        (fun x => x.2.1 ≤ x.1.1 ∧ x.1.2.2.2.2 + x.2.2.2 ≤ 1),
      T (x.1.1 - x.2.1, x.1.2.1, x.1.2.2.1 + x.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2 + x.2.2.2) x.2 ≤
    ∑ y ∈ (rowsAt q ×ˢ stepsAt q).filter (fun y => y.1.1 + y.2.1 ≤ q), T y.1 y.2 := by
  refine sum_le_of_injOn _ _
    (fun x => ((x.1.1 - x.2.1, x.1.2.1, x.1.2.2.1 + x.2.2.1, x.1.2.2.2.1,
      x.1.2.2.2.2 + x.2.2.2), x.2)) ?_ ?_ _ _ (fun _ _ => Nat.le_refl _)
  · rintro ⟨⟨l, i, g, F, G⟩, ⟨n, t, h⟩⟩ hx ⟨⟨l', i', g', F', G'⟩, ⟨n', t', h'⟩⟩ hy e
    simp only [Finset.mem_coe, Finset.mem_product, rowsAt, stepsAt,
      Finset.mem_filter, Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at e ⊢
    omega
  · rintro ⟨⟨l, i, g, F, G⟩, ⟨n, t, h⟩⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, rowsAt, stepsAt, Finset.mem_range] at hx ⊢
    omega

#print axioms sum_le_of_injOn
#print axioms reindex_le
end WarmCore.Intake.Light

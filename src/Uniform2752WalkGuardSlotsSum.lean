import Uniform2752WalkGuardReindex
namespace WarmCore.Intake.Light
section
open Finset Token

/-- Entries `(k,i,g,c,F,G,C)` with `k+i+g+c ≤ q`, `F ≤ 1`, `G ≤ min g 1`, `C ≤ min c 1`. -/
def entriesAt (q : Nat) : Finset (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  (range (q+1) ×ˢ range (q+1) ×ˢ range (q+1) ×ˢ range (q+1) ×ˢ range 2 ×ˢ range 2 ×ˢ range 2).filter
    fun x => x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 ≤ q ∧ x.2.2.2.2.2.1 ≤ x.2.2.1 ∧
      x.2.2.2.2.2.2 ≤ x.2.2.2.1

theorem bridge_gross (W : Occupancy) (q : Nat) :
    accumulate (fun k => gross W q k) (q + 1) =
      ∑ x ∈ entriesAt q, W x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2 := by
  simp only [acc_eq, gross, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2))
    (fun y => ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1, y.2.2.2.2.2.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, i, g, c, F, G, C⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, entriesAt, Finset.mem_filter,
      Finset.mem_product] at hx ⊢
    omega
  · rintro ⟨k, i, g, c, F, G, C⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, entriesAt, Finset.mem_filter,
      Finset.mem_product] at hx ⊢
    omega
  · intro x _
    rfl
  · intro y _
    rfl
  · intro x _
    rfl

theorem slots_le (q : Nat) (R : Nat → Nat → Nat → Nat → Nat → Nat) :
    ∑ x ∈ (entriesAt q).filter (fun x => x.1 + x.2.1 ≤ 9),
        WarmCore.Bits.part 1024 (R (x.1 + x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
          (if x.2.2.2.2.1 = 1 then x.1 + x.2.1 + 1 + x.1 else x.1) ≤
    ∑ y ∈ ((rowsAt q) ×ˢ range (2 * q + 2)).filter
        (fun y => y.1.1 ≤ 9 ∧ y.2 < 2 * y.1.1 + 2),
      WarmCore.Bits.part 1024 (R y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2) y.2 := by
  refine sum_le_of_injOn _ _
    (fun x => ((x.1 + x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2),
      if x.2.2.2.2.1 = 1 then x.1 + x.2.1 + 1 + x.1 else x.1)) ?_ ?_ _ _
    (fun _ _ => Nat.le_refl _)
  · rintro ⟨k, i, g, c, F, G, C⟩ hx ⟨k', i', g', c', F', G', C'⟩ hy e
    simp only [Finset.mem_coe, Finset.mem_filter, entriesAt, Finset.mem_product,
      Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at e ⊢
    by_cases h1 : F = 1 <;> by_cases h2 : F' = 1 <;> simp only [h1, h2, if_true, if_false] at e <;>
      omega
  · rintro ⟨k, i, g, c, F, G, C⟩ hx
    simp only [Finset.mem_filter, entriesAt, Finset.mem_product, Finset.mem_range, rowsAt] at hx ⊢
    by_cases h1 : F = 1 <;> simp only [h1, if_true, if_false] <;> omega
end
section
open Finset Token

theorem read_sum_le (q : Nat) (R : Bank) :
    ∑ x ∈ (entriesAt q).filter (fun x => x.1 + x.2.1 ≤ 9),
        read R x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 ≤
      ∑ o ∈ rowsAt q, (if o.1 ≤ 9 then
        ∑ j ∈ range (2 * o.1 + 2),
          WarmCore.Bits.part 1024 (R o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2) j else 0) := by
  refine Nat.le_trans (slots_le q R) ?_
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_le_sum
  intro o ho
  have hoq : o.1 ≤ q := by
    simp only [rowsAt, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ho
    omega
  by_cases h9 : o.1 ≤ 9
  · rw [if_pos h9, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset (fun j hj => ?_)
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · rw [if_neg h9]
    refine Nat.le_trans (Nat.le_of_eq (Finset.sum_eq_zero ?_)) (Nat.zero_le _)
    intro j _
    try dsimp only
    rw [if_neg (by omega)]
end
end WarmCore.Intake.Light

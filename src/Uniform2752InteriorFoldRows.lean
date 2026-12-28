import Uniform2752InteriorFoldSum
import Uniform2752SpillWire

/-! Statement and proofs; built by the lead before landing.

InteriorFold plan §2 (docs/reduction/Uniform2754WorkerThreeInteriorFoldPlan.md), the 75 pair rows
`W(k,q) · prob q D ≤ spillTicks(k,q) + caseTicks(k,q)` for `k : Fin 3`, `4 ≤ q ≤ 28`, and their sum.

* `prob_split`: `prob q D ≤ prob q (¬A) + prob q (D ∧ A)` for any event `A`.
* `pair_row`: one row. The part off `A` is paid by `notA_spill` at `u = 16·2^k` from the helper
  ticket sets of the plan's table (marginals `h₁ … h₄`, cover of `¬A`), and a spill ceiling
  `W · spillS u q ≤ sp`; the part on `A` by a case bound `W · prob q (D ∧ A) ≤ cs`.
* `joint_of_rows`: the 75 rows and `∑ (sp + cs) ≤ N` give `2^20 · totalCost exactRows ≤ N`.
* `joint_fold`: at `N = 2239234048 = 2135.5 · 2^20`, `totalCost exactRows ≤ 4271/2`, the `joint`
  input of `hM1_of_fold`.

`W(k,q) = 2^20 · 10^6 · weightW k q` (`ticks_eq`). Named hypotheses: the event `A`, the helper sets
and their marginals and cover (the same form as `security_inputs`), the spill ceilings `hsp`, the
case bounds `hcs` (the schedule proof of §§3–5) and the tick sum `total` (§6). Jointly satisfiable:
`A` always true, empty helper sets, `sp`, `cs` the left sides; `total` is then the claim itself. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold

/-- The tick weight of a pair. -/
def W (k : Fin 3) (q : ℕ) : ℚ := 2^20 * 10^6 * weightW k q

theorem W_nonneg (k : Fin 3) (q : ℕ) : 0 ≤ W k q := by
  unfold W; have := weightW_nonneg k q; positivity

theorem prob_split (n : ℕ) (D A : Bucket n → Ticket → Prop) :
    prob n D ≤ prob n (fun a r => ¬ A a r) + prob n (fun a r => D a r ∧ A a r) := by
  unfold prob
  rw [← avgPlus]
  refine avgMono fun a => ?_
  rw [← avgPlus]
  refine avgMono fun r => ?_
  unfold Masks.ind
  by_cases hD : D a r <;> by_cases hA : A a r <;> simp [hD, hA]

/-- One pair row of §2. -/
theorem pair_row (k : Fin 3) (q : ℕ) (A : Bucket q → Ticket → Prop)
    (B₁ B₂ : Ticket → Fin q → Finset Ticket)
    (B₃ : Ticket → Fin 10 → Fin q → Finset Ticket) (B₄ : Ticket → Fin 11 → Fin q → Finset Ticket)
    (h₁ : ∀ r l, ((B₁ r l).card : ℚ) ≤ Fintype.card Ticket * (1 / ((16 * 2^k.val : ℕ) : ℚ)))
    (h₂ : ∀ r l, ((B₂ r l).card : ℚ) ≤
      Fintype.card Ticket * (1 / (16 * ((16 * 2^k.val : ℕ) : ℚ))))
    (h₃ : ∀ r b l, ((B₃ r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 2048))
    (h₄ : ∀ r b l, ((B₄ r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 1024))
    (cover : ∀ a r, ¬ A a r →
      34 ≤ (_root_.Uniform2752.Spill.hits (B₁ r) a).card ∨
      19 ≤ (_root_.Uniform2752.Spill.hits (B₂ r) a).card ∨
      (∃ b, 13 ≤ (_root_.Uniform2752.Spill.hits (B₃ r b) a).card) ∨
      ∃ b, 15 ≤ (_root_.Uniform2752.Spill.hits (B₄ r b) a).card)
    {sp cs : ℚ} (hsp : W k q * spillS (16 * 2^k.val) q ≤ sp)
    (hcs : W k q * prob q (fun a r => interiorD k q a r ∧ A a r) ≤ cs) :
    W k q * prob q (interiorD k q) ≤ sp + cs := by
  have s := notA_spill (16 * 2^k.val) q A B₁ B₂ B₃ B₄ h₁ h₂ h₃ h₄ cover
  have p := prob_split q (interiorD k q) A
  have w := W_nonneg k q
  have m1 := mul_le_mul_of_nonneg_left p w
  have m2 := mul_le_mul_of_nonneg_left s w
  rw [mul_add] at m1
  linarith only [m1, m2, hsp, hcs]

/-- The 75 rows and the tick sum bound the joint interior cost. -/
theorem joint_of_rows (A : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop)
    (B₁ B₂ : (k : Fin 3) → (n : ℕ) → Ticket → Fin n → Finset Ticket)
    (B₃ : (k : Fin 3) → (n : ℕ) → Ticket → Fin 10 → Fin n → Finset Ticket)
    (B₄ : (k : Fin 3) → (n : ℕ) → Ticket → Fin 11 → Fin n → Finset Ticket)
    (h₁ : ∀ k n r l, ((B₁ k n r l).card : ℚ) ≤ Fintype.card Ticket * (1 / ((16 * 2^k.val : ℕ) : ℚ)))
    (h₂ : ∀ k n r l, ((B₂ k n r l).card : ℚ) ≤
      Fintype.card Ticket * (1 / (16 * ((16 * 2^k.val : ℕ) : ℚ))))
    (h₃ : ∀ k n r b l, ((B₃ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 2048))
    (h₄ : ∀ k n r b l, ((B₄ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 1024))
    (cover : ∀ k n a r, ¬ A k n a r →
      34 ≤ (_root_.Uniform2752.Spill.hits (B₁ k n r) a).card ∨
      19 ≤ (_root_.Uniform2752.Spill.hits (B₂ k n r) a).card ∨
      (∃ b, 13 ≤ (_root_.Uniform2752.Spill.hits (B₃ k n r b) a).card) ∨
      ∃ b, 15 ≤ (_root_.Uniform2752.Spill.hits (B₄ k n r b) a).card)
    (sp cs : Fin 3 → ℕ → ℚ)
    (hsp : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 →
      W k (i.val+1) * spillS (16 * 2^k.val) (i.val+1) ≤ sp k (i.val+1))
    (hcs : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 →
      W k (i.val+1) * prob (i.val+1) (fun a r => interiorD k (i.val+1) a r ∧ A k (i.val+1) a r)
        ≤ cs k (i.val+1))
    {N : ℚ} (total : ∑ k : Fin 3, ∑ i : Fin 28,
      (if 4 ≤ i.val + 1 then sp k (i.val+1) + cs k (i.val+1) else 0) ≤ N) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ N := by
  rw [ticks_eq]
  refine le_trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_) total
  split_ifs with hq
  · exact pair_row k (i.val+1) (A k (i.val+1)) (B₁ k _) (B₂ k _) (B₃ k _) (B₄ k _)
      (h₁ k _) (h₂ k _) (h₃ k _) (h₄ k _) (cover k _) (hsp k i hq) (hcs k i hq)
  · exact le_rfl

/-- The `joint` input of `hM1_of_fold` from the rows at `N = 2135.5 · 2^20` ticks. -/
theorem joint_fold (A : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop)
    (B₁ B₂ : (k : Fin 3) → (n : ℕ) → Ticket → Fin n → Finset Ticket)
    (B₃ : (k : Fin 3) → (n : ℕ) → Ticket → Fin 10 → Fin n → Finset Ticket)
    (B₄ : (k : Fin 3) → (n : ℕ) → Ticket → Fin 11 → Fin n → Finset Ticket)
    (h₁ : ∀ k n r l, ((B₁ k n r l).card : ℚ) ≤ Fintype.card Ticket * (1 / ((16 * 2^k.val : ℕ) : ℚ)))
    (h₂ : ∀ k n r l, ((B₂ k n r l).card : ℚ) ≤
      Fintype.card Ticket * (1 / (16 * ((16 * 2^k.val : ℕ) : ℚ))))
    (h₃ : ∀ k n r b l, ((B₃ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 2048))
    (h₄ : ∀ k n r b l, ((B₄ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 1024))
    (cover : ∀ k n a r, ¬ A k n a r →
      34 ≤ (_root_.Uniform2752.Spill.hits (B₁ k n r) a).card ∨
      19 ≤ (_root_.Uniform2752.Spill.hits (B₂ k n r) a).card ∨
      (∃ b, 13 ≤ (_root_.Uniform2752.Spill.hits (B₃ k n r b) a).card) ∨
      ∃ b, 15 ≤ (_root_.Uniform2752.Spill.hits (B₄ k n r b) a).card)
    (sp cs : Fin 3 → ℕ → ℚ)
    (hsp : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 →
      W k (i.val+1) * spillS (16 * 2^k.val) (i.val+1) ≤ sp k (i.val+1))
    (hcs : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 →
      W k (i.val+1) * prob (i.val+1) (fun a r => interiorD k (i.val+1) a r ∧ A k (i.val+1) a r)
        ≤ cs k (i.val+1))
    (total : ∑ k : Fin 3, ∑ i : Fin 28,
      (if 4 ≤ i.val + 1 then sp k (i.val+1) + cs k (i.val+1) else 0) ≤ 2239234048) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  have h := joint_of_rows A B₁ B₂ B₃ B₄ h₁ h₂ h₃ h₄ cover sp cs hsp hcs total
  linarith only [h]

#print axioms prob_split
#print axioms pair_row
#print axioms joint_of_rows
#print axioms joint_fold

end InteriorFold
end
end Short2755.Primary.RootGame.Alias29.Reentry

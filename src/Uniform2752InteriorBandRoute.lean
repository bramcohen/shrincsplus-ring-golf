import Uniform2752InteriorBands
import Uniform2752InteriorFoldSpill
import Uniform2752InteriorFoldHelpers

/-! Charge the intersection of the interior event and the helper count
limits directly to the bands selected for each group. The schedule
comparison, the band averages, and the numerical tick checks are inputs.
The spill and helper bounds come from the existing row proofs. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold.Bands

/-- A witness gives a branch, a date and a positive count. Its first
covering cap supplies a single summand paying for this draw. -/
theorem dom_of_count (plan : Plan) (k : Fin 3) (q : ℕ)
    (sched : Bool × ℕ × ℕ → Bucket q → Ticket → ℚ)
    (pos : ∀ c ∈ cases plan k q, ∀ a r, 0 ≤ sched c a r)
    (witness : ∀ a r, interiorD k q a r → Helpers.A k q a r →
      ∃ t j m, j ∈ dates k t ∧ 0 < m ∧ m ≤ q ∧
        ∀ e ∈ caps q (plan k q t j), prev q (plan k q t j) e < m → m ≤ e →
          1 ≤ sched (t,e,j) a r) :
    ∀ a r, interiorD k q a r → Helpers.A k q a r →
      1 ≤ ∑ c ∈ cases plan k q, sched c a r := by
  intro a r hd ha
  obtain ⟨t,j,m,hj,hm,hq,pay⟩ := witness a r hd ha
  obtain ⟨e,he,lo,hi⟩ := first_cover q (plan k q t j) hm hq
  exact (pay e he lo hi).trans
    (single_le_sum (fun c hc => pos c hc a r) (mem_cases.mpr ⟨hj,he⟩))

theorem hcs_of_bands (plan : Plan) (k : Fin 3) (q : ℕ) (A : Bucket q → Ticket → Prop)
    (sched : Bool × ℕ × ℕ → Bucket q → Ticket → ℚ)
    (pos : ∀ c ∈ cases plan k q, ∀ a r, 0 ≤ sched c a r)
    (dom : ∀ a r, interiorD k q a r → A a r → 1 ≤ ∑ c ∈ cases plan k q, sched c a r)
    (X ticks : Bool × ℕ × ℕ → ℚ)
    (hX : ∀ c ∈ cases plan k q,
      avg (fun a : Bucket q => avg (fun r : Ticket => sched c a r)) ≤
        X c / ((16 * 2^k.val : ℚ)^q * 2^200))
    (hT : ∀ c ∈ cases plan k q, W k q * (X c / ((16 * 2^k.val : ℚ)^q * 2^200)) ≤ ticks c) :
    W k q * prob q (fun a r => interiorD k q a r ∧ A a r) ≤ ∑ c ∈ cases plan k q, ticks c := by
  have hp : prob q (fun a r => interiorD k q a r ∧ A a r) ≤
      ∑ c ∈ cases plan k q, avg (fun a : Bucket q => avg (fun r : Ticket => sched c a r)) := by
    unfold prob
    rw [← avg_fsum]
    refine avgMono fun a => ?_
    rw [← avg_fsum]
    refine avgMono fun r => ?_
    unfold Masks.ind
    split_ifs with h
    · exact dom a r h.1 h.2
    · exact sum_nonneg fun c hc => pos c hc a r
  have w := W_nonneg k q
  calc W k q * prob q (fun a r => interiorD k q a r ∧ A a r)
      ≤ W k q * ∑ c ∈ cases plan k q, X c / ((16 * 2^k.val : ℚ)^q * 2^200) :=
        mul_le_mul_of_nonneg_left (hp.trans (sum_le_sum hX)) w
    _ = ∑ c ∈ cases plan k q, W k q * (X c / ((16 * 2^k.val : ℚ)^q * 2^200)) := mul_sum _ _ _
    _ ≤ ∑ c ∈ cases plan k q, ticks c := sum_le_sum hT

/-- The 75 rows in ticks for any plan and any total budget. -/
theorem joint_of_route (plan : Plan) {N : ℚ}
    (sched : (k : Fin 3) → (n : ℕ) → Bool × ℕ × ℕ → Bucket n → Ticket → ℚ)
    (pos : ∀ k n, ∀ c ∈ cases plan k n, ∀ a r, 0 ≤ sched k n c a r)
    (dom : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
        1 ≤ ∑ c ∈ cases plan k (i.val+1), sched k (i.val+1) c a r)
    (X ticks : Fin 3 → ℕ → Bool × ℕ × ℕ → ℚ)
    (hX : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ c ∈ cases plan k (i.val+1),
      avg (fun a : Bucket (i.val+1) => avg (fun r : Ticket => sched k (i.val+1) c a r)) ≤
        X k (i.val+1) c / ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200))
    (hT : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ c ∈ cases plan k (i.val+1),
      W k (i.val+1) * (X k (i.val+1) c / ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200)) ≤
        ticks k (i.val+1) c)
    (total : ∑ k : Fin 3, ∑ i : Fin 28, (if 4 ≤ i.val + 1 then
      (spillTicks k (i.val+1) : ℚ) + ∑ c ∈ cases plan k (i.val+1), ticks k (i.val+1) c else 0)
        ≤ N) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ N :=
  joint_of_rows Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) (fun k q => ∑ c ∈ cases plan k q, ticks k q c)
    spill_ceil
    (fun k i hq => hcs_of_bands plan k (i.val+1) (Helpers.A k (i.val+1))
      (sched k (i.val+1)) (pos k _) (dom k i hq) (X k (i.val+1)) (ticks k (i.val+1))
      (hX k i hq) (hT k i hq)) total

/-- Convert the selected grid's tick budget to the rounded joint bound. -/
theorem grid_bound
    (h : 2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 241335/100 := by
  linarith only [h]

#print axioms dom_of_count
#print axioms hcs_of_bands
#print axioms joint_of_route
#print axioms grid_bound
end InteriorFold.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry

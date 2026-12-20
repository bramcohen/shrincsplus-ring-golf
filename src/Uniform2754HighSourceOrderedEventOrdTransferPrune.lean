import Uniform2754HighSourceOrderedEventOrdTransferPrices

/-! Recover prices on the full chain from prices on rows that can
still finish. Propagate mass forward, even on the discarded rows. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestChain
variable {α : Type} (C : RequestChain α) (live : ℕ → α → Prop)

structure ClosedDiscard (n : ℕ) : Prop where
  no_return : ∀ t, 10 ≤ t → t < 10+n → ∀ x ∈ C.states t, ¬live t x →
    ∀ y ∈ C.states (t+1), live (t+1) y → C.edge t x y = 0
  terminal : ∀ x ∈ C.states (10+n), ¬live (10+n) x → ∀ U, C.finish x U = 0

def keep (t : ℕ) := (C.states t).filter (live t)

structure LivePrices (n : ℕ) where
  price : ℕ → α → ℝ
  factor : ℕ → ℝ
  closing : ℝ
  pos : ∀ t, 0 < factor t
  start : ∀ x ∈ keep C live 10, C.initial x ≤ price 10 x
  step : ∀ t, 10 ≤ t → t < 10+n → ∀ y ∈ keep C live (t+1),
    ∑ x ∈ keep C live t, price t x * C.edge t x y ≤ factor t * price (t+1) y
  last : ∑ x ∈ keep C live (10+n), price (10+n) x * (∑ U, C.finish x U) ≤ closing

variable {C live} {n : ℕ} (L : C.LivePrices live n) (h : C.ClosedDiscard live n)

def LivePrices.flow : ℕ → α → ℝ
  | 0, x => C.initial x
  | k+1, y =>
    (∑ x ∈ C.states (10+k), LivePrices.flow k x * C.edge (10+k) x y) / L.factor (10+k)

include h in
theorem LivePrices.live_le (k : ℕ) (hk : k ≤ n) (y : α) (hy : y ∈ C.keep live (10+k)) :
    L.flow k y ≤ L.price (10+k) y := by
  induction k generalizing y with
  | zero => exact L.start y hy
  | succ k ih =>
    rw [flow,div_le_iff₀ (L.pos _),mul_comm (L.price _ _)]
    have hz : ∑ x ∈ C.states (10+k), L.flow k x * C.edge (10+k) x y =
        ∑ x ∈ C.keep live (10+k), L.flow k x * C.edge (10+k) x y := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro x hx hn
      have hnx : ¬ live (10+k) x := fun hv => hn (mem_filter.mpr ⟨hx,hv⟩)
      rw [h.no_return _ (by omega) (by omega) x hx hnx y
        (mem_filter.mp hy).1 (mem_filter.mp hy).2,mul_zero]
    rw [hz]
    refine le_trans ?_ (L.step (10+k) (by omega) (by omega) y hy)
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (ih (by omega) x hx) (C.edge_nn _ _ _)

def LivePrices.extend (h : C.ClosedDiscard live n) : C.Prices n where
  price t := L.flow (t-10)
  factor := L.factor
  closing := L.closing
  factor_nn t := (L.pos t).le
  start _ _ := le_rfl
  step t ht _ y _ := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    simp only [Nat.add_sub_cancel_left, Nat.add_assoc, flow]
    rw [mul_div_cancel₀ _ (L.pos _).ne']
  last := by
    simp only [Nat.add_sub_cancel_left]
    have he : ∑ x ∈ C.states (10+n), L.flow n x * (∑ U, C.finish x U) =
        ∑ x ∈ C.keep live (10+n), L.flow n x * (∑ U, C.finish x U) := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro x hx hn
      have hnx : ¬ live (10+n) x := fun hv => hn (mem_filter.mpr ⟨hx,hv⟩)
      simp [h.terminal x hx hnx]
    rw [he]
    exact (sum_le_sum fun x hx => mul_le_mul_of_nonneg_right
      (L.live_le h n le_rfl x hx) (sum_nonneg fun U _ => C.finish_nn x U)).trans L.last

#print axioms LivePrices.extend
end RequestChain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl

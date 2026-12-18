import Alias29ContactsPairPack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 11000

variable {H : Type} [Fintype H] [DecidableEq H]
variable (q R Z D : ℕ) (A : ℕ → ℕ → ℚ)
def row (q R Z D : ℕ) (A : ℕ → ℕ → ℚ) :=
  ∑ n ∈ range ((q+1)^2), let e := n%(q+1); let l := n/(q+1)
    (unpack R Z n:ℚ) / (D:ℚ)^(e+l) * A e l

theorem rowEq (ρ : H → Bool → ℕ) (h : Fintype.card H ≤ q)
    (s : (∏ j, (1+ρ j false+ρ j true)) < R) :
    row q R (code ρ q R) D A = ∑ p, (ticks ρ p:ℚ) /
      (D:ℚ)^(load p false+load p true) * A (load p false) (load p true) := by
  have w : ∀ p ∈ (univ : Finset (Pick H)), address q p ∈ range ((q+1)^2) :=
    fun p _ => mem_range.mpr (addrMax q h p)
  rw [row,←sum_fiberwise_of_maps_to w]
  apply sum_congr rfl
  intro n hn; dsimp only
  rw [getCode ρ q R h s n (mem_range.mp hn),atDegree,Nat.cast_sum,sum_div,sum_mul]
  apply sum_congr rfl
  intro p hp
  have v := (loadMax p false).trans h
  have e : load p false < q+1 := by omega
  rw [←(mem_filter.mp hp).2,address,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt e,zero_add]

structure Capacity (g : H → Status) (u b q R Z D : ℕ) : Prop where
  positive : 0 < D
  size : Fintype.card H ≤ q
  rates : ∃ ρ : H → Bool → ℕ,
    (∀ j d, sideRate (g j) u b (some d) * D ≤ ρ j d) ∧
    (∏ j, (1+ρ j false+ρ j true)) < R ∧ code ρ q R = Z

theorem stepBound (g : H → Status) (u b : ℕ) (F : Local H) (i j : Bool)
    (c : Capacity g u b q R Z D)
    (h : ∀ p, weight g u b p ≠ 0 →
       avg (fun x => panel g u b x F i j p) ≤ A (load p false) (load p true))
    (pos : ∀ e l, 0 ≤ A e l) :
    avg (fun x => linear u b x defer F i j g) ≤ row q R Z D A := by
  obtain ⟨d,m,ρ,v,s,rfl⟩ := c
  rw [activeMean,rowEq q R D A ρ m s]
  apply sum_le_sum
  intro p _
  have y := priceTicks ρ D d g u b v p
  have z : 0 ≤ weight g u b p := prod_nonneg fun _ _ => rateNonneg ..
  by_cases w : weight g u b p=0
  · rw [w,zero_mul];exact mul_nonneg (z.trans y) (pos ..)
  exact (mul_le_mul_of_nonneg_left (h p w) z).trans (mul_le_mul_of_nonneg_right y (pos ..))
#print axioms stepBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

import HeavyExitNormal2752
import Uniform2752InteriorBandExitBudget

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open Uniform2752InteriorBandRates

theorem release_cost (p : Path) (d : Leg) (adj : adjacentRelease p d)
    (z : Bool) (dest : if z then distant p d.start d.dst else normalTarget p d.start d.dst)
    (ne : d.delta ≠ 0) (t : ℕ) (finish : d.finish = t+1) :
    exitsAt d.start t z ∧ d.delta * 2048 ≤ if z then 3 else 1 := by
  have low := release_low p d adj z dest ne
  have high : d.lag ≤ 10 := by
    have := (d.support ne).2.1
    unfold Leg.lag
    omega
  have eq : d.lag = d.start-(t+1) := by rw [Leg.lag,finish]
  rw [d.exact_charge ne]
  cases z <;> simp only [Bool.false_eq_true, if_false, if_true] at low ⊢
  · have h : d.lag = 10 := by omega
    exact ⟨Or.inl (by omega),by rw [h]; norm_num [lagCharge]⟩
  rcases (show d.lag = 9 ∨ d.lag = 10 by omega) with h | h
  · exact ⟨Or.inr ⟨rfl,by omega⟩,by rw [h]; norm_num [lagCharge]⟩
  exact ⟨Or.inl (by omega),by rw [h]; norm_num [lagCharge]⟩

theorem release_budget (p : Path) (I : Inputs) (k : Fin 3) (width : I.u = 16 ↔ k = 0)
    (E : Fin 9 → Finset X)
    (limit : InteriorFold.Bands.adjusted k (fun b => (E b).card) ≤ I.e)
    (s dst : ℕ) (z : Bool) (hs : s ≤ 45) (guard : z = true → s = 44)
    (dest : if z then distant p s dst else normalTarget p s dst)
    (cost : X → ℚ) (actual : ∀ l, cost l ≠ 0 → ∃ t x : ℕ,
      adjacentRelease p ⟨t+1,s,x,dst⟩ ∧ cost l = (Leg.mk (t+1) s x dst).delta ∧
      ∀ b : Fin 9, t / 4 = b.val → l ∈ E b) :
    ∑ l, cost l ≤ (extra I s z : ℚ) / 2048 := by
  apply (le_div_iff₀ (by norm_num : (0:ℚ) < 2048)).mpr
  rw [sum_mul]
  have both (l : X) (ne : cost l ≠ 0) :
      (∃ t, exitsAt s t z ∧ ∀ b : Fin 9, t / 4 = b.val → l ∈ E b) ∧
      cost l * 2048 ≤ if z then 3 else 1 := by
    obtain ⟨t,x,adj,eq,mem⟩ := actual l ne
    rw [eq] at ne ⊢
    obtain ⟨a,b⟩ := release_cost p _ adj z dest ne t rfl
    exact ⟨⟨t,a,mem⟩,b⟩
  refine exit_allowance I k width E limit s z hs guard _ ?_ ?_
  · intro l ne
    exact (both l (fun h => ne (by simp [h]))).1
  intro l
  by_cases h : cost l = 0
  · cases z <;> norm_num [h]
  exact (both l h).2

#print axioms release_cost
#print axioms release_budget
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor

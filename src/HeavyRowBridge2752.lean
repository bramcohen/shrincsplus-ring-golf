import HeavyPathPrice2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

attribute [local irreducible] Finset.univ
set_option maxRecDepth 12000

variable {q : ℕ} (k : Fin 3) (j : ℕ) (G : Bucket q → Ticket → Prop)
  (w : Bucket q → Ticket → ℚ)

def routeMass (f : Timeline) : ℚ :=
  avg fun a => avg fun r =>
    if G a r ∧ allowed (physical k q) a r ∧ physicalPath k a r j = f then w a r else 0

theorem fourth_eq : decide (k.val = 1 ∧ q = 29) = extra k q := by
  have h : k.val = 1 ↔ k = 1 := ⟨fun e => Fin.ext e,fun e => by rw [e]; rfl⟩
  simp [extra,h]

theorem route_split (e : ℕ) (p : Rates) :
    (avg fun a => avg fun r =>
      if G a r ∧ atPeak k false (decide (k.val = 1 ∧ q = 29)) e a r then w a r else 0) =
      ∑ f ∈ chosen k j (extra k q) e p, routeMass k j G w f := by
  rw [fourth_eq]
  unfold routeMass
  rw [← avg_fsum]
  refine congrArg avg (funext fun a => ?_)
  rw [← avg_fsum]
  refine congrArg avg (funext fun r => ?_)
  by_cases h : G a r ∧ atPeak k false (extra k q) e a r
  · have ok : allowed (physical k q) a r := h.2.1
    have mem : physicalPath k a r j ∈ chosen k j (extra k q) e p := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [peak_eq k a r _ (physical_reflects k a r ok j) j p]
      exact h.2.2
    rw [if_pos h,sum_eq_single_of_mem _ mem]
    · exact (if_pos ⟨h.1,ok,rfl⟩).symm
    · intro f _ ne
      exact if_neg fun h' => ne h'.2.2.symm
  · rw [if_neg h]
    symm
    refine sum_eq_zero fun f hf => if_neg fun h' => h ⟨h'.1,h'.2.1,?_⟩
    have hb := (mem_filter.mp hf).2
    rw [← h'.2.2,peak_eq k a r _ (physical_reflects k a r h'.2.1 j) j p] at hb
    exact hb

theorem route_value (e : ℕ) (p : Rates)
    (pos : ∀ b c, 0 ≤ p.guard b c)
    (price : ∀ a r, G a r → allowed (physical k q) a r →
      (∀ z, MiddleBook.test k z (physicalPath k a r j z) ≤ e) →
      routeMass k j G w (physicalPath k a r j) ≤ scalarPrice k a r j p) :
    (avg fun a => avg fun r =>
      if G a r ∧ atPeak k false (decide (k.val = 1 ∧ q = 29)) e a r then w a r else 0) ≤
      exactBill (schedule k j p) k q (extra k q) e := by
  rw [route_split k j G w e p]
  refine sum_le_sum fun f hf => ?_
  change routeMass k j G w f ≤ costPath k q j p f
  by_cases existsPath : ∃ a r, G a r ∧ allowed (physical k q) a r ∧ physicalPath k a r j = f
  · obtain ⟨a,r,gate,ok,rfl⟩ := existsPath
    rw [physical_cost]
    exact price a r gate ok ((maximum_le (schedule k j p).stages (physicalPath k a r j) e).mp
      (mem_filter.mp hf).2.1)
  have none (a : Bucket q) (r : Ticket) :
      ¬ (G a r ∧ allowed (physical k q) a r ∧ physicalPath k a r j = f) :=
    fun h => existsPath ⟨a,r,h⟩
  have zero : routeMass k j G w f = 0 := by simp [routeMass,none,avg]
  rw [zero]
  exact cost_nn k q j p f pos

#print axioms fourth_eq
#print axioms route_split
#print axioms route_value
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook

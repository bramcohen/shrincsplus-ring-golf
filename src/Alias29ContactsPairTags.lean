import Alias29ContactsPairScalar
import Alias29ContactsPairCombine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 8000
variable {H : Type} (r : H → Choice)
def edge (j : H) := (r j).shape.finalBit-1
def four (j : H) := (r j).radius=4 ∧ ∀ k, (r k).radius=4 → edge r j ≤ edge r k
def two (j : H) := ∃ h : ∃ k, (r k).radius=2, h.choose=j
def defer : Marks H := fun a j => decide (four a j ∨ two a j)

theorem isTwo (j : H) (e : two r j) : (r j).radius=2 := by
  obtain ⟨h,rfl⟩ := e
  exact h.choose_spec

theorem uniqueTwo (j k : H) (e : two r j) (f : two r k) : j=k := by
  obtain ⟨h,rfl⟩ := e
  obtain ⟨l,rfl⟩ := f
  rfl

theorem existsFour [Fintype H] (h : ∃ k, (r k).radius=4) : ∃ j, four r j := by
  let s := univ.filter (fun j => (r j).radius=4)
  obtain ⟨j,hj,least⟩ := exists_min_image s (edge r)
    (by obtain ⟨k,hk⟩ := h;exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩)
  exact ⟨j,(mem_filter.mp hj).2,fun k hk => least k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩

theorem safeDefer : safe (defer (H:=H)) := by
  intro a j
  refine ⟨(allPaid (a j)).1,?_⟩
  intro h p
  exact decide_eq_true (Or.inl ⟨h,fun k _ => by simp [edge,p]⟩)

def has (n : ℕ) := ∃ k, (r k).radius=n
def couponFactor (n : ℕ) : ℚ := if has r n then n else 1

theorem coupon (j : H) :
    cost g u b (defer r j) (r j) * (if four r j then (4:ℚ) else 1) *
      (if two r j then (2:ℚ) else 1) = cost g u b false (r j) := by
  by_cases e : four r j
  · have f : ¬two r j := fun h => by have := isTwo r j h;have := e.1;omega
    have v : (r j).shape ≠ .dark := by
      have t := e.1;cases h : r j with
      | muted i o z => simp [Choice.shape]
      | plain s => cases s <;> simp [Choice.radius,Run.wide,h] at t ⊢
    simp [defer,e,f,cost,v,prepaid,e.1]
  by_cases f : two r j
  · have t := isTwo r j f
    have v : (r j).shape ≠ .dark := by
      cases h : r j with
      | muted i o z => simp [Choice.shape]
      | plain s => cases s <;> simp [Choice.shape,Choice.radius,Run.wide,h] at t ⊢
    simp [defer,e,f,cost,v,prepaid,t]
  simp [defer,e,f]

variable [Fintype H]
theorem prodSingle (s : H → Prop) [DecidablePred s] (v : ℚ)
    (h : ∀ j k, s j → s k → j=k) :
    (∏ j, if s j then v else 1) = if ∃ j, s j then v else 1 := by
  split
  · rename_i t;obtain ⟨j,t⟩ := t
    rw [prod_eq_single j,if_pos t]
    · intro k _ e;exact if_neg (fun f => e (h k j f t))
    simp
  rename_i e
  exact prod_eq_one (fun j _ => if_neg fun f => e ⟨j,f⟩)

theorem productCoupon (g : H → Status) (u b : ℕ)
    (h : ∀ j k, four r j → four r k → j=k) :
    (∏ j, cost (g j) u b (defer r j) (r j)) * couponFactor r 4 * couponFactor r 2 =
      ∏ j, cost (g j) u b false (r j) := by
  have a : (∃ j, four r j) ↔ has r 4 := ⟨by rintro ⟨j,f⟩;exact ⟨j,f.1⟩, existsFour r⟩
  have c : (∃ j, two r j) ↔ has r 2 := by
    constructor
    · rintro ⟨j,e⟩;exact ⟨j,isTwo r j e⟩
    intro e;exact ⟨e.choose,e,rfl⟩
  have l := prodSingle (four r) 4 h
  have k := prodSingle (two r) 2 (uniqueTwo r)
  simp only [a] at l;simp only [c] at k
  simp only [couponFactor,Nat.cast_ofNat,←l,←k,←prod_mul_distrib,coupon]

#print axioms productCoupon
#print axioms safeDefer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

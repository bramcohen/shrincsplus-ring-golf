import Uniform2754HighSourceOrderedEventOrdPinFlow
import Mathlib.Tactic.Ring

/-! First and mixed coefficients of products with unit constant term. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {p q : α} {f g : PinFlow α}

theorem single_mul (hf : f.coeff ∅ = 1) (hg : g.coeff ∅ = 1) (x : α) :
    (f*g).coeff {x} = f.coeff {x} + g.coeff {x} := by
  have h : ({x} : Finset α).powerset = {∅,{x}} := by
    ext s
    simp [subset_singleton_iff]
  rw [mul_coeff,h,sum_pair (by simp)]
  simp [hf,hg,add_comm]

theorem mixed_mul (hp : p ≠ q) (hf : f.coeff ∅ = 1) (hg : g.coeff ∅ = 1) :
    (f*g).coeff {p,q} = f.coeff {p,q} + g.coeff {p,q} +
      f.coeff {p} * g.coeff {q} + f.coeff {q} * g.coeff {p} := by
  have h : ({p,q} : Finset α).powerset = {∅,{p},{q},{p,q}} := by
    ext s
    rw [mem_powerset]
    simp only [mem_insert,mem_singleton]
    constructor
    · intro hs
      by_cases h1 : p ∈ s <;> by_cases h2 : q ∈ s
      · exact Or.inr (Or.inr (Or.inr (Subset.antisymm hs (by intro i hi; simp at hi; rcases hi with rfl|rfl <;> assumption))))
      · right; left
        ext i
        simp only [mem_singleton]
        exact ⟨fun hi => (mem_insert.mp (hs hi)).resolve_right (fun e => h2 ((mem_singleton.mp e) ▸ hi)),
          fun e => e.symm ▸ h1⟩
      · right; right; left
        ext i
        simp only [mem_singleton]
        exact ⟨fun hi => (mem_insert.mp (hs hi)).resolve_left (fun e => h1 (e ▸ hi)) |>
          mem_singleton.mp,fun e => e.symm ▸ h2⟩
      · left
        exact eq_empty_iff_forall_notMem.mpr fun i hi => by
          have hi' := hs hi
          simp only [mem_insert,mem_singleton] at hi'
          rcases hi' with rfl|rfl <;> contradiction
    · rintro (rfl|rfl|rfl|rfl) <;> simp
  have e1 : ({p,q} : Finset α) \ {p} = {q} := by
    rw [sdiff_singleton_eq_erase,erase_insert (by simp [hp])]
  have e2 : ({p,q} : Finset α) \ {q} = {p} := by
    rw [pair_comm,sdiff_singleton_eq_erase,erase_insert (by simp [hp.symm])]
  have c : ({p,q} : Finset α).card = 2 := card_pair hp
  have d₀ : (∅ : Finset α) ≠ {p,q} := by intro he; rw [← he,card_empty] at c; contradiction
  have d₁ (z : α) : ({z} : Finset α) ≠ {p,q} := by
    intro he; rw [← he,card_singleton] at c; contradiction
  rw [mul_coeff,h,sum_insert (by simp [d₀]),sum_insert (by simp [hp,d₁]),
    sum_insert (by simp [d₁]),sum_singleton,e1,e2]
  simp only [sdiff_empty,sdiff_self,bot_eq_empty,hf,hg,one_mul,mul_one]
  ac_rfl

def Factors (p q : α) (f : PinFlow α) : Prop :=
  f.coeff ∅ = 1 ∧ f.coeff {p,q} = f.coeff {p} * f.coeff {q}

theorem Factors.mul (h : Factors p q f) (k : Factors p q g) (hp : p ≠ q) :
    Factors p q (f*g) := by
  refine ⟨by rw [mul_coeff_empty,h.1,k.1,one_mul],?_⟩
  rw [mixed_mul hp h.1 k.1,single_mul h.1 k.1,single_mul h.1 k.1,h.2,k.2]
  ring

theorem Factors.one (p q : α) : Factors p q 1 := by simp [Factors,one_coeff]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow

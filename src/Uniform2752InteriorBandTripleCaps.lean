import Uniform2752InteriorBandDirectCaps
import Uniform2752InteriorBandTriples

/-! In complete triples every donor is direct. These columns
use the raw price without any surcharge. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def tripleDirect : ℕ → ℚ
  | 10 => 7
  | 11 => 4
  | 12 => 2
  | _ => 0

def early : Finset Arc := {(0,0),(0,1),(1,0),(1,1),(1,2)}

theorem early_sub : early ⊆ donors := by decide +kernel
theorem triple_sub : ∀ xs ∈ triples, xs.toFinset ⊆ early := by decide +kernel
theorem early_age : ∀ x ∈ early, x.1.val ≤ 1 := by decide +kernel
theorem early_price : ∀ x ∈ early, divisor x = base x := by decide +kernel

theorem no_pair : ∀ x ∈ early, ∀ y ∈ early, x.1 = y.1 → x ≠ y → apart 11 x y := by
  decide +kernel

theorem no_three : ∀ x ∈ early, ∀ y ∈ early, x.1.val = 1 → y.1.val = 1 →
    x ≠ y → ¬apart 12 x y → x.2.val ≠ 1 := by decide +kernel

variable {S : Finset Arc} {r : ℤ} {n : ℕ}

theorem triple_sum (h : Minimal S) (sub : S ⊆ early) (hit : ∀ x ∈ S, Hit n r x)
    (hn : 10 ≤ n) (dest : n = 10 → 1536 ≤ r ∧ r ≤ 2048) :
    ∑ x ∈ S, (raw n x : ℚ) ≤ tripleDirect n := by
  by_cases stop : 12 < n
  · have empty : S = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have := (hit x hx).1
      have := early_age x (sub hx)
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 13 ≤ n by omega)
    rw [empty,sum_empty,add_comm]
    exact le_rfl
  have hi : n ≤ 12 := by omega
  interval_cases n
  · have all (x : Arc) (hx : x ∈ S) : far x := by
      by_contra bad
      obtain ⟨l,u⟩ := ten_far x (early_sub (sub hx)) bad
      obtain ⟨_,z,a,b,e⟩ := hit x hx
      have := dest rfl
      unfold same at e
      omega
    have one := far_one h (sub.trans early_sub)
    rw [filter_true_of_mem all] at one
    refine single (by norm_num [tripleDirect]) one fun x hx => ?_
    have := early_age x (sub hx)
    interval_cases v : x.1.val <;> norm_num [raw,v,tripleDirect]
  · have one (i : Fin 6) : (S.filter fun x => x.1 = i).card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      obtain ⟨sx,a⟩ := mem_filter.mp hx
      obtain ⟨sy,b⟩ := mem_filter.mp hy
      by_contra ne
      exact conflict (hit x sx) (hit y sy) (no_pair x (sub sx) y (sub sy) (a.trans b.symm) ne)
    rw [← sum_filter_add_sum_filter_not S (fun x => x.1 = 0)]
    have eq : (S.filter fun x => ¬x.1 = 0) = S.filter fun x => x.1 = 1 := by
      ext x
      simp only [mem_filter]
      by_cases hx : x ∈ S
      · have := early_age x (sub hx)
        simp only [hx,true_and,Fin.ext_iff]
        norm_num
        omega
      simp [hx]
    rw [eq]
    change _ ≤ (4:ℚ)
    have cap (i : Fin 6) : ∑ x ∈ S with x.1 = i, (raw 11 x : ℚ) ≤ (2^(1+i.val)-1 : ℕ) := by
      refine single (by positivity) (one i) fun x hx => ?_
      rw [raw,(mem_filter.mp hx).2,show 12+i.val-11 = 1+i.val by omega]
    exact (add_le_add (cap 0) (cap 1)).trans (by norm_num)
  · have one (x : Arc) (hx : x ∈ S) : x.1.val = 1 := by
      have := (hit x hx).1
      have := early_age x (sub hx)
      omega
    have le : S.card ≤ 2 := by
      by_cases e : ∃ x ∈ S, x.2.val = 1
      · obtain ⟨x,hx,xe⟩ := e
        have b : S ⊆ {x} := by
          intro y hy
          by_contra bad
          have ne : x ≠ y := by intro eq; exact bad (mem_singleton.mpr eq.symm)
          exact no_three x (sub hx) y (sub hy) (one _ hx) (one _ hy) ne
            (conflict (hit _ hx) (hit _ hy)) xe
        exact (card_le_card b).trans (by simp)
      have b : S ⊆ {(1,0),(1,2)} := by
        intro x hx
        have q := one x hx
        have a := sub hx
        have no : x.2.val ≠ 1 := fun eq => e ⟨x,hx,eq⟩
        simp only [early,mem_insert,mem_singleton,Prod.ext_iff,Fin.ext_iff] at a ⊢
        norm_num at a ⊢
        omega
      exact (card_le_card b).trans (by decide)
    have cap (x : Arc) (hx : x ∈ S) : (raw 12 x : ℚ) ≤ 1 := by norm_num [raw,one x hx]
    refine (sum_le_sum cap).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    change _ ≤ (2:ℚ)
    exact_mod_cast le

#print axioms triple_sum
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct

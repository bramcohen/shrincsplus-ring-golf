import Uniform2752InteriorBandTripleCaps

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {S : Finset Arc} {r : ℤ}

theorem nine_interval (i x : ℕ) (age : i ≤ 7) (pos : 1 ≤ x) (hi : x ≤ 2^i) :
    1 ≤ (2*(x:ℤ)-1)*size (7-i) ∧ (2*(x:ℤ)+1)*size (7-i) ≤ 384 := by
  interval_cases i <;> norm_num [size] at hi ⊢ <;> omega

theorem nine_same_date {x t j : ℤ} (lo : 1 ≤ x) (hi : x ≤ 255)
    (tl : 256 ≤ t) (tu : t ≤ 511)
    (offset : j = 0 ∨ j = 512 ∨ j = 513 ∨ j = 1024 ∨ j = -512 ∨ j = -513 ∨ j = -1024) :
    ¬ same (1024+x) (t+j) := by
  unfold same
  omega

theorem nine_hit_far {x : Arc} {t j : ℤ} (hx : x ∈ donors)
    (tl : 256 ≤ t) (tu : t ≤ 511) (jl : 512 ≤ j) (ju : j ≤ 1537)
    (hit : Hit 9 (t+j) x) : far x := by
  by_contra bad
  unfold far at bad
  have ub : x.2.val ≤ 2^x.1.val := (mem_filter.mp ((donors_iff x).mp hx).1).2
  obtain ⟨a,b⟩ := nine_interval x.1.val x.2.val (by omega) (by omega) ub
  obtain ⟨_,z,hz,lt,e⟩ := hit
  unfold left at hz
  unfold right at lt
  unfold same at e
  change (2*(x.2.val:ℤ)-1)*size (7-x.1.val) ≤ z at hz
  change z < (2*(x.2.val:ℤ)+1)*size (7-x.1.val) at lt
  omega

theorem nine_point : ∀ x ∈ donors, far x → raw 9 x * base x * 15 ≤ 403 * divisor x := by
  decide +kernel

variable {t j : ℤ}

theorem guard_nine (h : Minimal S) (sub : S ⊆ donors)
    (tl : 256 ≤ t) (tu : t ≤ 511) (jl : 512 ≤ j) (ju : j ≤ 1537)
    (hit : ∀ x ∈ S, Hit 9 (t+j) x) : ∑ x ∈ S, price 9 x ≤ 403/15 := by
  have f (x : Arc) (hx : x ∈ S) := nine_hit_far (sub hx) tl tu jl ju (hit x hx)
  have one := far_one h sub
  rw [filter_true_of_mem f] at one
  refine single (by norm_num) one fun x hx => ?_
  simpa using price_le (by decide : 0 < 15) (nine_point x (sub hx) (f x hx))

theorem guard_nine_triple (h : Minimal S) (sub : S ⊆ early)
    (tl : 256 ≤ t) (tu : t ≤ 511) (jl : 512 ≤ j) (ju : j ≤ 1537)
    (hit : ∀ x ∈ S, Hit 9 (t+j) x) : ∑ x ∈ S, (raw 9 x : ℚ) ≤ 15 := by
  have f (x : Arc) (hx : x ∈ S) := nine_hit_far (early_sub (sub hx)) tl tu jl ju (hit x hx)
  have one := far_one h (sub.trans early_sub)
  rw [filter_true_of_mem f] at one
  refine single (by norm_num) one fun x hx => ?_
  have := early_age x (sub hx)
  interval_cases a : x.1.val <;> norm_num [raw,a]

#print axioms nine_interval
#print axioms nine_same_date
#print axioms nine_hit_far
#print axioms nine_point
#print axioms guard_nine
#print axioms guard_nine_triple
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct

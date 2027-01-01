import HeavyRootPass2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Codes
variable {C : Type}

variable (s : Scheme X C) (E : X → X → Prop) {I : Type}
  (T : Finset I) (P : I → C → Prop) (μ A : I → ℚ)

def passing (l : List C) := T.filter fun i => accepts (P i) l

theorem exchange (ms : List (Menu s)) :
    (∑ i ∈ T, μ i * (ms.map (score s (P i))).prod) =
      ∑ l ∈ choices s ms, factor s l * ∑ i ∈ passing T P l, μ i := by
  simp_rw [multiply]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [passing,← mul_sum,sum_filter,mul_sum]
  exact sum_congr rfl fun i _ => by
    by_cases h : accepts (P i) l <;> simp [h,mul_comm]

theorem bound (ms : List (Menu s)) (F : Finset X → ℚ)
    (pos : ∀ i ∈ T, 0 ≤ μ i)
    (pays : ∀ i ∈ T, A i ≤ (ms.map (score s (P i))).prod)
    (records : ∀ l ∈ choices s ms, (∑ i ∈ passing T P l, μ i) ≤ value s E F l) :
    (∑ i ∈ T, μ i * A i) ≤ integrate E (ms.map Menu.root) F := by
  apply (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (pays i hi) (pos i hi)).trans
  rw [exchange,expansion]
  exact sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (records l hl) (factor_nn s l)

theorem roots (pre post : List (Menu s)) (m : Menu s) (F : Finset X → ℚ)
    (pos : ∀ i ∈ T, 0 ≤ μ i)
    (first : ∀ i ∈ T, A i ≤ score s (P i) m)
    (ordinary : ∀ i ∈ T, ∀ a ∈ pre ++ post, 1 ≤ score s (P i) a)
    (records : ∀ l ∈ choices s (pre ++ m :: post).reverse,
      (∑ i ∈ passing T P l, μ i) ≤ value s E F l) :
    (∑ i ∈ T, μ i * A i) ≤
      integrate E (pre.map Menu.root ++ m.root :: post.map Menu.root).reverse F := by
  simpa only [List.map_reverse,List.map_append,List.map_cons] using
    bound s E T P μ A (pre ++ m :: post).reverse F pos
      (fun i hi => pay_first s (P i) pre post m (ordinary i hi) _ (first i hi)) records
end Codes

#print axioms Codes.exchange
#print axioms Codes.bound
#print axioms Codes.roots
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor

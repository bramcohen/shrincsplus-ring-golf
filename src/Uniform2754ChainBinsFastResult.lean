import Uniform2754ChainBinsFastNine
import Uniform2754SmallMasks
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Uniform2754.Small.Digits
set_option maxHeartbeats 3800000
set_option maxRecDepth 20000
set_option exponentiation.threshold 60000

def core (k t l r : ℕ) (total timed : ℤ) (center free : ℕ) : ℤ :=
  let n := k + (t+l)
  (if total = 0 then 0 else total * product9 n true (read9 center free r 0) k t l) +
  (if 0 < k then
    if timed = 0 then 0 else
      timed * signed8 (fun m =>
        let v := read9 center free r m
        product9 n true v k t l - product9 n false v k t l)
   else 0)

def fused (u b k t l r x y z w : ℕ) :=
  core k t l r (allTimes b x y z w) (byTime b x y z w)
    (rolled u b x y z w .center) (rolled u b x y z w .free)

theorem perSlot (u b k t l r x y z w : ℕ)
    (ht : ∀ i, Paths.tuple4 x y z w i ≤ Paths.cap b+1) (hr : usedRole r) :
    fused u b k t l r x y z w =
      maskValue u b k t l r 0 false x y z w +
      (if 0 < k then signed8 (fun m => maskValue u b k t l r m true x y z w) else 0) := by
  have e (m : ℕ) (h : m < 16) (he : m%2=0) :
      read9 (rolled u b x y z w .center) (rolled u b x y z w .free) r m =
        nine u b r m (Paths.tuple4 x y z w) := fast9Eq _ _ _ _ _ _ _ _ ht hr h he
  simp only [fused,core,signed8,maskValue,e 0 (by decide) (by decide),e 2 (by decide) (by decide),
    e 4 (by decide) (by decide),e 6 (by decide) (by decide),e 8 (by decide) (by decide),
    e 10 (by decide) (by decide),e 12 (by decide) (by decide),e 14 (by decide) (by decide),
    Bool.false_eq_true,if_false,if_true,sub_zero,mul_add,mul_sub]
  congr 1
  · split <;> simp [*]
  split
  · split <;> simp [*]
  rfl

theorem fusedEq (u b k t l r : ℕ) (hr : usedRole r) :
    Uniform2754.Small.Digits.result u b k t l r = scan b (fused u b k t l r) := by
  by_cases h : 0 < k
  all_goals
    simp only [Uniform2754.Small.Digits.result,side,scan,signed8,Uniform2754.Small.Packed.Dense.isum_eq,h,if_true,if_false,add_zero,
      ←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl; intro x hx
    apply sum_congr rfl; intro y hy
    apply sum_congr rfl; intro z hz
    apply sum_congr rfl; intro w hw
    simp only [mem_range] at hx hy hz hw
    have hv : ∀ i, Paths.tuple4 x y z w i ≤ Paths.cap b+1 := by
      intro i
      fin_cases i
      · exact Nat.le_of_lt_succ hx
      · exact Nat.le_of_lt_succ hy
      · exact Nat.le_of_lt_succ hz
      · exact Nat.le_of_lt_succ hw
    simp [perSlot _ _ _ _ _ _ _ _ _ _ hv hr,h,signed8]

#print axioms fusedEq
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill

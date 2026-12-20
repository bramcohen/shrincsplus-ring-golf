import Uniform2754HighSourceOrderedEventOrdOverflowExtend
import Uniform2754HighSourceOrderedEventOrdMultiProduct

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (a : ℕ) (xs ys : List Helper)
  (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)

/-- Replace any starting status by companion, and allow extra companion
rows. The added patterns can be arbitrary. -/
theorem overflow_le (ht : a+4 ≤ 46) (hi : ∀ i ∈ xs, FitsHelper k x a i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    let F := groupPay paid fee tail n
    iidValue k x a xs F ≤ (xs.map (fun i => probability i.keep)).prod *
      refFold k a none ((xs ++ ys).map force) F := by
  apply (product_le k x a xs paid fee tail n ht hi hf hn hm).trans
  apply mul_le_mul_of_nonneg_left
  · apply (extend_many k a xs ys _ (benefits_group paid fee tail n hf hn hm)).trans
    exact force_all k a _ _ (group_slices paid fee tail n hf hn hm)
  apply List.prod_nonneg
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact probNN _

theorem group_nonneg (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    (hn : ∀ i ≤ 16, 0 ≤ tail i) (l : List Outcome) : 0 ≤ groupPay paid fee tail n l := by
  unfold groupPay
  apply mul_nonneg _ (hn _ (min_le_left _ _))
  apply prod_nonneg
  intro i _
  split
  · norm_num
  exact (hf i).1

/-- On the overflow row only, drop the forbidden-resolution test. -/
theorem overflow_front (p : Fin 4) (ht : a+4 ≤ 46) (hi : ∀ i ∈ xs, FitsHelper k x a i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    iidValue k x a xs (frontGroup paid fee tail n p) ≤
      (xs.map (fun i => probability i.keep)).prod *
      refFold k a none ((xs ++ ys).map force) (groupPay paid fee tail n) := by
  apply le_trans _ (overflow_le k x a xs ys paid fee tail n ht hi hf hn hm)
  unfold iidValue weight
  apply avgMono
  intro y
  split
  · dsimp only [frontGroup]
    split
    · exact group_nonneg paid fee tail n hf hn _
    exact le_rfl
  exact le_rfl

#print axioms overflow_le
#print axioms overflow_front
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

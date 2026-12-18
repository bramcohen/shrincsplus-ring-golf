import Alias29ContactsGuardTerms
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem supportSum {A : Type} (I : Finset A) (m d : A → ℚ) {s M D x : ℚ}
    (hm : ∀ a, 0 ≤ m a) (hd : ∀ a, 0 ≤ d a) (hx : 0 ≤ x) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (l : ∑ a ∈ I, m a ≤ s*M) (r : ∑ a ∈ I, d a ≤ s*D) :
    ∑ a ∈ I, quote (m a) (d a) x ≤ s*quote M D x := by
  have e := (spec hM hD hx).2.1
  refine (sum_le_sum (s:=I) (fun a _ => quoteMin (hm a) (hd a) hx e)).trans ?_
  rw [sum_add_distrib,←sum_mul,←sum_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right l (sub_nonneg.mpr e))
    (mul_le_mul_of_nonneg_right r (sq_nonneg _))).trans_eq ?_
  unfold quote
  ring

theorem ratePos (q : ℕ) (s : Count) (b : Bool) : 0 ≤ quoteRate q s b := by
  unfold quoteRate
  dsimp only
  positivity

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X]
  {u : ℕ} (p : X → Path) (key : X → Fin u) (v : Word44)
theorem lastGood (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    {x : ℚ} (hx : 0 ≤ x) {F : Next}
    (last : ∀ s i, i ≤ 65 → endPrice (Fintype.card H) x s i ≤ F s i) :
    Good (H:=H) p key v (terms p v x hx) 11 F := by
  intro g o S M old i hi
  have nz : 0 ≤ ∏ j, M j := prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (totalHistory hu hw (old j))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (last o.count i hi) nz)
  refine le_trans (le_of_eq (sum_congr rfl (fun a ha =>
    closed o old a (Fintype.mem_piFinset.mp ha) x hx i))) ?_
  have m := boundedMoment p o hu hw old false
  have d := boundedMoment p o hu hw old true
  have f : 0 ≤ Lanes.factor i := by unfold Lanes.factor;positivity
  by_cases h : i=0 ∨ o.count.k=0
  · simp only [endPrice,h,if_true,←sum_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right m hx
  simp only [endPrice,if_neg h]
  refine supportSum _ _ _ (fun a => momentPositive ..)
    (fun a => mul_nonneg (mul_nonneg (momentPositive ..) (ratioPos ..)) f)
    hx (ratePos ..) (mul_nonneg (mul_nonneg (ratePos ..) (ratioPos ..)) f) m ?_
  rw [←sum_mul,←sum_mul,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d (ratioPos ..)) f
#print axioms lastGood
end
end Short2755.Primary.RootGame.Alias29.Reentry

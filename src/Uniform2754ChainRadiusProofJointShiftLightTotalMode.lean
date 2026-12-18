import Alias29ContactsPairRegistryEq
import Uniform2754ChainRadiusProofJointShiftTags
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset RapidRank
open _root_.Alias29.PairLite (registered)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

theorem joinedPortion (m : Mask) (P T : ℕ) (h : T ≤ P) :
    (∑ t : Fin 4,portion m P T (fun r => if r=t.val then 1 else 0)) =
    ∑ a : Fin 3, lineItem m P T a := by
  rw [← show portion m P T (fun _ => 1) =
      ∑ t : Fin 4,portion m P T (fun r => if r=t.val then 1 else 0) by
        simpa only [mul_one] using (portionSum m P T (fun _ => 1)).symm]
  rw [← show Paired.invoice m P T (fun _ => 1) =
      ∑ a : Fin 3,lineItem m P T a by simpa only [mul_one] using invoiceSum m P T (fun _ => 1)]
  unfold portion Paired.invoice
  simp only [mul_one]
  split <;> omega

def taggedLine (u b k : ℕ) (n : Bool → ℕ) (i j : Bool) (s : ℕ) (h : Bool) :=
  ∑ a : Fin 3, if markNext i j h a then channel u b k n false i h s a else 0

theorem pullPayment (p : Bool) (z : Mask → ℕ) :
    (if p then ∑ d, z d else 0) = ∑ d, (if p then z d else 0) := by
  cases p <;> simp

theorem modesBound (u b k : ℕ) (n : Bool → ℕ) (i j : Bool) (s : ℕ) (h : Bool)
    (hs : s ≤ populationSize k n) :
    ∑ t : Fin 4, modeWord u b k n i j s h t ≤ taggedLine u b k n i j s h := by
  simp only [modeWord,taggedLine,channel,coefficient,Bool.false_eq_true,if_false,
    pullPayment]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun d _ => ?_
  by_cases hy : pending d=h ∧ paid j d=true
  · have p := thinSmaller u b k n (needMask i d) d s (Nat.lt_succ_of_le hs)
    simp only [if_pos hy,if_pos hy.1,joinedPortion _ _ _ p]
    refine sum_le_sum fun a _ => ?_
    by_cases z : lineItem (needMask i d) (unitCoeff u b k n (needMask i d) false d s)
        (unitCoeff u b k n (needMask i d) true d s) a = 0
    · rw [z];exact Nat.zero_le _
    have eq := markNeeded i j d a _ _ z hy.2
    rw [hy.1] at eq
    rw [if_pos eq]
  · simp only [if_neg hy,sum_const_zero,Nat.zero_le]

def cachedLine (u b k e l : ℕ) (i j : Bool) (s : ℕ) (h : Bool) :=
  let lane := fun a : Fin 3 =>
    if markNext i j h a then loadField registered u b k e l i h a s else 0
  lane 0 + lane 1 + lane 2

theorem cacheBound (u b k e l : ℕ) (i j : Bool) (s : ℕ) (h : Bool)
    (hq : k+e+l≤6) (hs : s ≤ k+e+l) :
    ∑ t : Fin 4, modeWord u b k (lanes e l) i j s h t ≤ cachedLine u b k e l i j s h := by
  refine (modesBound _ _ _ _ _ _ _ _ hs).trans_eq ?_
  simp only [cachedLine,loadFieldEq registered registered_ok u b k e l i h _ s hq hs,
    taggedLine,Fin.sum_univ_three]

#print axioms cacheBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric

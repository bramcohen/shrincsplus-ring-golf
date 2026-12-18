import Uniform2754ChainRadiusProofJointShiftLightTotalMode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset RapidRank
open _root_.Alias29.PairLite (registered)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

theorem pendingBlank : ∀ d : Mask, pending d=false → d ≠ ∅ → (needMask false d).Nonempty := by
  decide +kernel

theorem blankLine (u b k : ℕ) (n : Bool → ℕ) (s : ℕ) (a : Fin 3) (ha : a≠2) :
    channel u b k n false false false s a =
    lineItem ∅ (unitCoeff u b k n ∅ false ∅ s) (unitCoeff u b k n ∅ true ∅ s) a := by
  unfold channel
  rw [sum_eq_single_of_mem ∅ (mem_univ _)]
  · rw [show pending ∅=false by decide,show needMask false ∅=∅ by decide,if_pos rfl]
    rfl
  intro d _ hd
  split
  · next h => rw [lineItem,if_pos (pendingBlank d h hd),if_neg ha]
  rfl

def blankPrice (k e l s : ℕ) :=
  loadField registered 16 7 k e l false false 0 s + loadField registered 16 7 k e l false false 1 s

theorem blankEq (k e l s : ℕ) (hq : k+e+l≤6) (hs : s ≤ k+e+l) :
    blankPrice k e l s =
      4 * (unitCoeff 16 7 k (lanes e l) ∅ true ∅ s + unitCoeff 16 7 k (lanes e l) ∅ false ∅ s) := by
  have h := thinSmaller 16 7 k (lanes e l) ∅ ∅ s (Nat.lt_succ_of_le hs)
  simp only [blankPrice,loadFieldEq registered registered_ok 16 7 k e l false false _ s hq hs,
    blankLine _ _ _ _ _ 0 (by decide),blankLine _ _ _ _ _ 1 (by decide)]
  simp [lineItem]
  omega

def livePrice (k e l s : ℕ) :=
  4*(fullCoeff 16 7 k (lanes e l) ∅ true s + fullCoeff 16 7 k (lanes e l) ∅ false s)
  - blankPrice k e l s

theorem liveEq (k e l s : ℕ) (hq : k+e+l≤6) (hs : s ≤ k+e+l) :
    livePrice k e l s = ∑ m ∈ (univ : Finset Mask).erase ∅,
      4 * (unitCoeff 16 7 k (lanes e l) ∅ true m s + unitCoeff 16 7 k (lanes e l) ∅ false m s) := by
  have ok : s < populationSize k (lanes e l)+1 := Nat.lt_succ_of_le hs
  unfold livePrice
  rw [coveredFull _ _ _ _ _ _ s ok,coveredFull _ _ _ _ _ _ s ok,← sum_add_distrib,mul_sum,
    blankEq _ _ _ _ hq hs,← Finset.add_sum_erase _ _ (mem_univ (∅ : Mask))]
  omega

#print axioms liveEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric


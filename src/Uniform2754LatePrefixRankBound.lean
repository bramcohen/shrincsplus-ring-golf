import Uniform2754LatePrefixCount
import Uniform2754LatePrefixRankPrice
import Uniform2754LatePrefixRound

/-! The fold may remove unmarked lanes before computing a block price.
Rank probabilities are then bounded by the integer price divided by 2^48. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset Contacts RankMask
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

theorem wins_eq (b : ℕ) : wins b = digitTest b := by
  funext z y t
  unfold wins digitTest Paths.digitAt
  rw [Nat.mod_eq_of_lt t.isLt]
  rfl

theorem restrict_price {I J W T : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype W] [Nonempty W] [DecidableEq T]
    (test : W → W → T → Prop) (mask : I → Finset T) (sub : J → Finset T)
    (R E : Finset T) (f : J ↪ I) (copy : ∀ i, mask (f i) = sub i)
    (rest : ∀ i, i ∉ Set.range f → mask i = ∅) :
    price test mask R E = price test sub R E := by
  rw [price_eq, price_eq]
  apply congrArg avg
  funext z
  rw [RankMask.factors, RankMask.factors]
  apply sum_congr rfl
  intro D _
  congr 1
  let v := fun i => ((RankMask.below test z (mask i ∩ (D ∪ E))).card : ℚ) / Fintype.card W
  have eq : ∏ i, v i = ∏ i ∈ univ.map f, v i := by
    symm
    apply prod_subset (subset_univ _)
    intro i _ h
    have e := rest i (by simpa [Set.mem_range] using h)
    have nz : (Fintype.card W : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [v,e,RankMask.below,nz]
  rw [prod_map] at eq
  simpa only [v,copy] using eq

def passSet (l : List ℕ) (fail : ℕ) := dates (l.foldl (· ||| ·) 0) \ dates fail

theorem compact_price (t : ℕ) (last : Bool) (l : List ℕ) :
    let f := if last then 2^(t%4) else 0
    price (digitTest (t/4)) (marksOf l) (passSet l f) (dates f) ≤
      (rankPrice t last l : ℚ) / unit := by
  dsimp only
  let b := t/4
  let f := if last then 2^(t%4) else 0
  have pos : 0 < wordCount b := by unfold wordCount; split_ifs <;> decide
  have posU : 0 < unit := by decide
  rw [←wins_eq]
  change price (wins b) (marksOf l) (passSet l f) (dates f) ≤ _
  unfold rankPrice
  split
  · have nz : (unit : ℚ) ≠ 0 := by exact_mod_cast posU.ne'
    let _ : Nonempty (Index b) := ⟨⟨0,pos⟩⟩
    rw [div_self nz, price_eq]
    refine le_trans ?_ (le_of_eq (avgConst (A:=Index b) 1))
    apply avgMono
    intro z
    unfold probability
    refine le_trans ?_ (le_of_eq (avgConst (A:=Fin l.length → Index b) 1))
    apply avgMono
    intro y
    unfold Masks.ind
    split <;> norm_num
  · unfold price passSet
    rw [←rankCount_eq, Fintype.card_fin, Fintype.card_fin,
      ←pow_succ, ←Nat.cast_pow]
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (fixed_bound (rankCount b f l).toNat unit (d:=(wordCount b)^(l.length+1))
        (by positivity) posU)
    have le : rankCount b f l ≤ ((rankCount b f l).toNat : ℤ) := by omega
    exact_mod_cast le

#print axioms restrict_price
#print axioms compact_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

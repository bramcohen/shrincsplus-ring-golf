import Uniform2754ChainPrefixProofOpenTiles
import Uniform2754ChainPrefixProofOpenGapBound
import Uniform2754ChainPrefixProofOpenBinomial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges

open LateCount.Full
variable {j : ℕ} (v : LateCount.Full.Population k n j x)

theorem unitFloor (a : Fin n) : 1/2048 ≤ v.unit a := by
  have h : 1 ≤ v.base a := by
    have hd : 1 ≤ dated (j+1) (v.r a) (v.d a) := by
      unfold dated
      apply le_min
      · simp only [baseFee,priorFee]
        split_ifs <;> decide
      · exact Nat.succ_le_of_lt (by positivity)
    unfold LateCount.Full.Population.base datedRate
    split_ifs
    · norm_num
    · norm_num
    · exact_mod_cast hd
  have w : 1 ≤ degreeScale k.val (j+1) := le_max_left ..
  unfold LateCount.Full.Population.unit
  exact le_trans (div_le_div_of_nonneg_right w (by norm_num))
    (le_mul_of_one_le_left (div_nonneg (zero_le_one.trans w) (by norm_num)) h)

def priorCost (xs : Demand n) := probability (history v.H) * 2 *
  (∏ a ∈ owners xs, v.unit a) * returnPrice xs

theorem costPos (xs : Demand n) : 0 ≤ priorCost v xs := by
  unfold priorCost returnPrice
  exact mul_nonneg (mul_nonneg (mul_nonneg (probNN _) (by norm_num))
    (prod_nonneg fun a _ => le_trans (by norm_num) (unitFloor v a))) (prod_nonneg fun a _ => by split <;> positivity)

def tileFee (g : ℤ) (u : Pattern) :=
  (∏ z ∈ u.route.toFinset, tileRate (3*g.toNat+2) z) / 5^(g.toNat+1)

theorem tileNN (g : ℤ) (u : Pattern) : 0 ≤ tileFee g u :=
  div_nonneg (prod_nonneg fun z _ => by unfold tileRate; positivity) (by positivity)

theorem fixedPrice (l : 32 ≤ j) (u : j < 34) {y g : ℤ} (small : g ≤ 28)
    {xs ys : Demand n} (reg : Regular (xs++ys)) :
    probability (fixedGap v y g xs ys) ≤ tileFee g (code (xs++ys)) *
      bonus (3*g.toNat+2) (xs++ys) (priorCost v (xs++ys)) := by
  have nn (r : ℕ) : 0 ≤ priorCost v (xs++ys) * freshCount (unused (xs++ys)).card r :=
    mul_nonneg (costPos v _) (by unfold freshCount; positivity)
  by_cases e : ∃ b, fixedGap v y g xs ys b
  · obtain ⟨b,h⟩ := e
    have sz := slotCount (h:=46-(j+12)) h.2.pos (by omega)
    apply (gapBound v l u small h).trans
    unfold tileFee bonus
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (tileProduct reg sz) (binomialMono sz nn)
      (sum_nonneg fun r _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (nn r)))
      (prod_nonneg fun z _ => by unfold tileRate; positivity)
  · have zero : probability (fixedGap v y g xs ys) = 0 := by
      simp [probability,avg,Masks.ind,not_exists.mp e]
    rw [zero]
    exact mul_nonneg (tileNN _ _) (sum_nonneg fun r _ =>
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (nn r)))
#print axioms fixedPrice
#print axioms unitFloor
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

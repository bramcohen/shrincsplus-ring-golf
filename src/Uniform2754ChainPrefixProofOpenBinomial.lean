import Uniform2754ChainPrefixProofOpenArea
import Uniform2754ChainRepairOuterHistory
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

theorem binomialMono {c d : ℕ} (h : c ≤ d) {f : ℕ → ℚ} (nn : ∀ r, 0 ≤ f r) :
    Tilt.binomial c f ≤ Tilt.binomial d f := by
  unfold Tilt.binomial
  refine le_trans (sum_le_sum (s:=range (c+1)) fun r _ =>
    mul_le_mul_of_nonneg_right (show (c.choose r : ℚ) ≤ d.choose r by
      exact_mod_cast Nat.choose_le_choose r h) (mul_nonneg (by positivity) (nn r))) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun r _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (nn r)))

def bonus (c : ℕ) (xs : Demand n) (w : ℚ) :=
  Tilt.binomial c (fun r => w * freshCount (unused xs).card r)

theorem poolBonus (S : Finset (Demand n)) (u : Pattern) (e : ∀ xs∈S,code xs=u)
    (w : Demand n → ℚ) (v : Fin n → ℚ) {m : ℚ} (nn : 0 ≤ m)
    (lo : ∀ i,1/2048 ≤ v i)
    (pay : ∀ xs∈S,w xs ≤ m * (∏ i∈owners xs,v i) * returnPrice xs) (c : ℕ) :
    (∑ xs ∈ S, bonus c xs (w xs)) ≤
      Tilt.binomial c (fun r => m*(1/2:ℚ)^u.bits * orderedCost univ v (u.degree+r)) := by
  unfold bonus Tilt.binomial
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  rw [← mul_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (RawGroups.single S u e w v nn lo pay r) (by positivity)) (by positivity)
#print axioms poolBonus
#print axioms binomialMono
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

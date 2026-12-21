import Uniform2754ChainLateProofDpAlphabet
import Uniform2754ChainLateProofDpBlockBridge

/-! The concrete four-date price satisfies both assumptions of the census bound. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
open Contacts Finset CensusDp Alive.RankMask
noncomputable section
variable {n j : ℕ}

def censusPrice (l d : List ℕ) (t : ℕ) (last : Bool) : ℚ :=
  let b := t/4
  CensusDp.blockPrice (fun z m => fractionAt b z (CensusDp.unpack m))
    (rankWeight b) (List.range (Paths.radix b)) (l ++ d) (failWord t last)

theorem censusPrice_nn (l d : List ℕ) (t : ℕ) (last : Bool) :
    0 ≤ censusPrice l d t last := CensusDp.blockPrice_nonneg _ _ _ _ _

theorem census_blocks (n : ℕ) : BlockIdentity n censusPrice := by
  intro l d t last b eq mask small fail clear perm
  unfold censusPrice
  dsimp only
  rw [eq,CensusDp.blockPrice,CensusDp.rawPrice_eq_lanes (fractionAt b.val) _ _
    (fraction_empty b.val) _ _ mask small fail clear perm,alphabet_price]
  apply max_eq_right
  rw [price_eq,avg]
  exact div_nonneg (sum_nonneg fun _ _ => probNN _) (by positivity)

theorem census_prices (hj : j < 44) (A : ℕ → Finset (Fin n)) (off : ∀ u > j, A u = ∅) :
    Prices j A censusPrice := prices_of_blocks hj off (census_blocks n)

#print axioms censusPrice_nn
#print axioms census_prices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover

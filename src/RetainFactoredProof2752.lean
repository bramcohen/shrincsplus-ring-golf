import RetainTariffScale2752
import RetainTariffCeil2752
import RetainFactoredScore2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
open Finset
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open RetainPacked2752.Products
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Reuse.Later.Walk2752.Source2752.Terminal (asleep_eq)

theorem factored_eq (q : ℕ) (ledger : List (List ℕ)) (T : RetainPacked2752.Tables) :
    factored q ledger T = RetainPacked2752.priceTables q ledger T := by
  funext d m r b s p y h D
  rw [factored]
  split
  · rename_i ok
    let B := ticketsAt q T d m r b s p D
    let P := ranksAt T s p y
    let a := q-b-s
    let z := h-(q-b+p)
    let L := b-p-D
    have okB (v i x : ℕ) (hx : D+i < x) : B v i x = 0 :=
      menu_zero q D x i _ _ hx
    have ha : q-s-p-(b-p) = a := by unfold a; omega
    have ho : min q (s+p) = s+p := by omega
    have hh : a+(s+p)+z = h := by unfold a z; omega
    have hs := tariff_scale q D a (s+p) L z B P (RetainPacked2752.basePrice ledger)
      (by unfold L a; omega) (by unfold z L; omega) okB
    rw [hh] at hs
    have hg (j : ℕ) : RetainPacked2752.menuGroups q T d m r b s p y D j =
        fun i x => ∑ v ∈ range 16, P v j * B v i x := by
      funext i x
      exact groups_linear q T d m r b s p y D j i x
    simp only [RetainPacked2752.priceTables, RetainPacked2752.feeCalc, add_eq, ha, ho, hg, hs]
    exact (tariffCeil_eq q D _).symm
  · rfl

theorem factoredScore_eq (s : RetainPacked2752.Config) (ledger : List (List ℕ)) (T : RetainPacked2752.Tables) :
    factoredScore s ledger T = RetainPacked2752.fastScore s ledger T := by
  rw [factoredScore, factored_eq, RetainPacked2752.cachedPlan_eq]
  <;> rfl

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots

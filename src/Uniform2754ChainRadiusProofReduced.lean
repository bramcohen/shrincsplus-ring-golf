import Uniform2754ChainRadiusProofFloor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

def menuLimit (n on : ℕ) :=
  if on ≤ 5 then on else if on ≤ 10 then min n 10 else n

def reducedMenu (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice)
    (v : Mask) (x : Summary8) (j : ℕ) :=
  let t := afterwards 7 g defer r
  let U := stats d g r t (univ \ Cohorts.live t) - x.2
  let c := adjust (radiusAt r) (dataCell d r U j)
  max 0 (PackedRow.run c.ctx n (menuLimit n (n-U .count)) c.withheldCount c.debits d m v (program n d))

theorem menuLimitEq (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice)
    (v : Mask) (x : Summary8) (j : ℕ) :
    menuPrice d m g r v x j = reducedMenu d m g r v x j := by
  let t := afterwards 7 g defer r
  let U := stats d g r t (univ \ Cohorts.live t) - x.2
  let c := adjust (radiusAt r) (dataCell d r U j)
  let on := n-U .count
  change max 0 ((c.bill n d m v (program n d))) =
      max 0 (PackedRow.run c.ctx n (menuLimit n on) c.withheldCount c.debits d m v (program n d))
  have eq : c.limit = if on ≤ 5 then on else min n (blockLimit on) := rfl
  rw [Cell.bill,eq]
  by_cases sm : on ≤ 10
  · simp only [menuLimit,blockLimit,sm,if_true]
    split <;> rfl
  have less : on ≤ n := Nat.sub_le _ _
  rw [if_neg (by omega : ¬on ≤ 5),menuLimit,if_neg (by omega : ¬on ≤ 5),if_neg sm]
  congr 1
  apply runConst
  · simp only [blockLimit,if_neg sm,if_neg (by omega : ¬on ≤ 5)]
    omega
  · omega

namespace RankPacking
local notation "K" => Finset.card (Cohorts.live T)

theorem payReduced {x : Summary8} (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (small : x.1 .count < 26)
    (u : ℕ) (v : Mask) (scale price E : ℕ) (B : ℕ → ℕ) (valid : 0 < E)
    (menu : ∀ j ≤ 6, reducedMenu d m g r v x j * E ≤ (B j : ℚ))
    (cost : net n K (x.1 .count) (x.1 .young) v B * scale ≤
      (price:ℤ) * E * denominator K (x.1 .count) (x.1 .young)) :
    priceRow u d m g r v x * scale ≤ (price:ℚ) := by
  apply payNet dom hx small u v scale price E B valid _ cost
  intro j hj
  rw [menuLimitEq]
  exact menu j hj

#print axioms payReduced
end RankPacking
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

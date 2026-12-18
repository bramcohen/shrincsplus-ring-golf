import Uniform2754SmallDueIndex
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
variable {z : Fin n → Run}
local notation "T" => afterwards 7 g defer r

def indexedCell (d : Fin 4) (g : Fin n → Status) (r : Fin n → Choice)
    (L : Finset (Fin n)) (j : ℕ) : Cell :=
  let C := sharedSet r L
  let t := afterwards 7 g defer r
  let a := n-j-L.card + ∑ x : ↥L, ageAt (t x.val)
  let on := n-L.card
  let ctx : Context := ⟨n,C.card,(L \ C).card,n-j,a,j,4,blockList d g t C⟩
  ⟨ctx,if on ≤ 5 then on else min n (blockLimit on),
    ∑ x,withheld d (r x),fun i => laterDue n (Ordinary2754.cap n) i r⟩

theorem index_eq (h : Clear g r z) (d : Fin 4) :
    PackedRow.physical (exactPrices h d) n 4 =
      indexedCell d g r (eligibleLate z) (Cohorts.live (Cohorts.moved 8 (afterwards 7 g defer r) z)).card := by
  have dc : Fintype.card (darkLabels g r z) =
      n - (Cohorts.live (Cohorts.moved 8 (afterwards 7 g defer r) z)).card := by
    rw [←lives_eq,Fintype.card_subtype_compl,Fintype.card_fin]
  unfold PackedRow.physical PackedRow.Prices.ctx context fineLimit rosterLimit Assignment.extra
  dsimp only
  rw [block_eq,ageSum h,dc,lives_eq,on_eq,Fintype.card_fin,shared_eq]
  rfl

def indexedPrice (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice) : Price8 n :=
  fun v S j => max 0 ((indexedCell d g r (lateSet (afterwards 7 g defer r) S) j).bill
    n d m v (program n d))

theorem indexedChecks (i : Fin 3) (d : Fin 4) (m : Mask) (g : Fin n → Status)
    (r : Fin n → Choice) :
    cellChecks guide i d m g r (indexedPrice d m g r) := by
  intro z hz _ _ v
  rw [index_eq,support_eq hz]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

#print axioms indexedChecks

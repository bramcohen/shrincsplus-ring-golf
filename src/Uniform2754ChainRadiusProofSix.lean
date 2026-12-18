import Uniform2754ChainRadiusProofDot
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

theorem sleepSix {c : ℕ} (h : 6 ≤ c) (n k : ℕ) :
    Signed.mix (sleepers n k) (ChainRim.price c) = pulse0 := by
  have e : ChainRim.price c = pulse0 := by funext i; simp [ChainRim.price,h]
  funext j
  rw [e,pulseMix]
  simp [sleepers,unspentFee,pulse0]

theorem evaluateSix {c c' : ℕ} (h : 6 ≤ c) (h' : 6 ≤ c')
    (d e N R n H n' H' : ℕ) (cs : List Assignment.Block) (a : ℕ → ℚ) (y : ℕ → ℕ → ℚ) :
    ChainRim.evaluate d e N R n H c cs a y =
    ChainRim.evaluate d e N R n' H' c' cs a y := by
  simp only [ChainRim.evaluate,rowEval,sleepSix h,sleepSix h']

def sixContext (c : Context) : Context := { c with dark := 0, recent := 0, active := 6 }

theorem listSix (c : Context) (h : 6 ≤ c.active) (u v : Cards) (fees : List (Bool → ℚ)) :
    listPrice c u v fees = listPrice (sixContext c) u v fees := by
  unfold listPrice
  dsimp only [sixContext]
  split
  · have same : finalRates (sixContext c) fees.length v.length v =
        finalRates c fees.length v.length v := by cases v <;> rfl
    unfold sixContext at same
    rw [same]
    apply evaluateSix h le_rfl
  · rfl

theorem runSix (c : Context) (h : 6 ≤ c.active) (q limit wh : ℕ) (debits : Fin 4 → ℕ)
    (d : Fin 4) (m v : Mask) (s : Selection) :
    PackedRow.run c q limit wh debits d m v s =
    PackedRow.run (sixContext c) q limit wh debits d m v s := by

  unfold PackedRow.run PackedRow.oneMask PackedRow.finalPrice
  simp only [listSix c h]
  rfl

theorem menuSix (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice)
    (v : Mask) (x : Summary8) (j : ℕ) :
    menuPrice d m g r v x j = menuPrice d m g r v x (min j 6) := by
  rcases le_total j 6 with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  let base := stats d g r (afterwards 7 g defer r) (univ \ Cohorts.live (afterwards 7 g defer r))
  let c := fun i => adjust (radiusAt r) (dataCell d r (base-x.2) i)
  change max 0 ((c j).bill n d m v (program n d)) = max 0 ((c 6).bill n d m v (program n d))
  unfold Cell.bill
  rw [runSix (c j).ctx h,runSix (c 6).ctx (by exact le_refl 6)]
  rfl

#print axioms menuSix
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

import Uniform2754ChainWarmProofTraceLagBill
import Uniform2754ChainWarmProofTraceLagTurn
import Uniform2754ChainWarmProofTraceLagRoute
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Send
namespace Sleep
open Send.Shared
open WarmCore.Intake.Light
open Direct.Inverse.Frames (asPoint marked)

theorem priceRaw (B : WarmCore.Cube) (m : Mask) (l n t j : ℕ) :
    Lag.price B (maskSlot m).val (l+n) n t j = sendNat B m l n t j := by
  simp [Lag.price,sendNat,Narrow.Carry.ceiling]

theorem earlyRaw (B : WarmCore.Cube) (q : ℕ) (d : Fin 4) (m : Mask)
    (count p lag j a h : ℕ) (s : Marked) (hm : m ∈ Bands.first d) :
    Lag.early B q d.val (maskSlot m).val count p lag j a h (asPoint s) =
      turnNat q d B s count m p (lag,j,a,h) := by
  let n := count-s.base.lit
  let f := fun t u b z : ℕ =>
    sendNat B m s.base.lit n t j *
      lateNumerator q d (sent s n t u b z) p a h lag
  unfold turnNat
  rw [if_pos hm]
  by_cases hn : s.base.lit ≤ count ∧ n < 26
  · have he : s.base.lit+n = count := Nat.add_sub_of_le hn.1
    have hh : Lag.early B q d.val (maskSlot m).val count p lag j a h (asPoint s) =
        Lag.route s.base.two s.base.three s.two s.three (q-s.base.size) n f := by
      unfold Lag.early;dsimp only
      rw [if_pos (show (asPoint s).k ≤ count ∧ count-(asPoint s).k < 26 from hn)]
      congr 1
      funext t u b z
      unfold f
      rw [←priceRaw,←lateRawEq]
      simp only [sent,he]
      try rfl
    rw [hh,routeEq]
    apply sum_congr rfl
    intro z _
    congr 1
    change (if totalOf z = n then _ else 0) =
      if totalOf z < 26 ∧ s.base.lit+totalOf z = count then
        sendNat B m s.base.lit (totalOf z) (z.1+z.2.1) j *
          lateNumerator q d (sent s (totalOf z) (z.1+z.2.1) z.1 (z.2.2.1+z.2.2.2.1) z.2.2.1)
            p a h lag else 0
    split
    next h => rw [if_pos (by omega),h]
    next h => rw [if_neg (by omega)]
  unfold Lag.early;dsimp only
  rw [if_neg (show ¬((asPoint s).k ≤ count ∧ count-(asPoint s).k < 26) from hn)]
  symm
  apply sum_eq_zero
  intro z _
  unfold sendTerm
  dsimp only
  rw [if_neg (by unfold n at hn;omega),mul_zero]

#print axioms earlyRaw

end Sleep
end Forward.RoundedRates.Send

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep WarmCore.Intake.Light
variable {i : Fin 28}

theorem rawBill (q : ℕ) (d : Fin 4) (m : Mask) (count lim p : ℕ) (k : LagKey)
    (R : List (Lag.Point × ℕ)) (hm : m ∈ Bands.first d)
    (hk : allowedLag q 26 count lim p k) :
    bill R (indexed q d count lim m p k) = turnRate p *
      (Lag.cost Bulk.Capped.grid.m q d.val (maskSlot m).val count p k.1 k.2.1 k.2.2.1 k.2.2.2 R:ℚ) := by
  induction R with
  | nil => simp [bill,Lag.cost]
  | cons r R ih =>
    unfold bill Lag.cost at ih ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,mul_add,ih]
    congr 1
    unfold indexed
    rw [turnEq _ _ _ _ (count,lim,m,m) _ _ hk,Nat.cast_mul]
    have he := earlyRaw Bulk.Capped.grid.m q d m count p k.1 k.2.1 k.2.2.1 k.2.2.2 (marked r.1) hm
    have hr : asPoint (marked r.1) = r.1 := rfl
    rw [hr] at he
    rw [he]
    exact mul_left_comm ..

#print axioms rawBill

def spectra (T : Frames i) (d : Fin 4) (count : ℕ) (m : Mask) (p : ℕ) (k : LagKey) :=
  ∑ a, RoundedRates.weight i a / ((2^192:ℕ):ℚ) * (turnRate p *
    (Lag.cost Bulk.Capped.grid.m (i.val+1) d.val (maskSlot m).val count p k.1 k.2.1 k.2.2.1 k.2.2.2
      (Lag.records (i.val+1) (T a).values):ℚ))

theorem spectraBound (T : Frames i) (d : Fin 4) (count lim : ℕ) (m : Mask) (p : ℕ)
    (k : LagKey) (hm : m ∈ Bands.first d) (hk : allowedLag (i.val+1) 26 count lim p k) :
    foldedWeight T d count lim m p k ≤ spectra T d count m p k := by
  apply (foldedBill T d count lim m p k).trans
  unfold spectra
  apply sum_le_sum
  intro a _
  rw [rawBill _ _ _ _ _ _ _ _ hm hk]

#print axioms spectraBound

theorem emptyRear (q lim e s j : ℕ) (hq : q ≤ 12) (big : Bool) :
    backRow q lim (∅ : Mask) big s e j = if e=0 ∧ s=0 ∧ j=0 then 1 else 0 := by
  have ht : ¬ 13 ≤ q := by omega
  simp [backRow,ht,finalRows,Wide.History2754.firstLoss,
    PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots,iLayer,oneTicket]

#print axioms emptyRear

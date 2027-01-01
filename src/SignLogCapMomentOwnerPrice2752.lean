import SignLogCapMomentHTPrice2752
import Uniform2752OwnerTables

/-! # Ideal Owner search price and 4-stage defect allowance bounds (`SignerFreshArrays2752.md`, `CERT.3.2.6`)

Trace-independent ideal bounds for `CERT.3.2.6`:
* **§1 (`owner_ideal_bound`)**: connects `Uniform2752OwnerTables.ownerPrice` (for all three widths
  `w ∈ {w16, w32, w64}`) directly to `zWidth w * ((CountScreen.data 0).multiplier : ℝ) / 10^10`,
  dropping the nonnegative `Shortage.bill * R^...` term and combining fixed blocks (`780143`,
  `793974`, `807293`) + `97` + search fee (`31132`, `34612`, `45472`) = `widthBlocks`.
* **§2 (`owner_shortage_le`, `owner_loss_allowance_le`, `ht{0,1,2}_loss_allowance_le`)**:
  proves that the shortage bills (`bill16`, `bill32`, `bill64` and `2^-33`, `2^-38`, `2^-44`)
  plus the exact `2^-119` repeat-pair allowances (`173341810`, `171714530`, `172077378` for
  Owner and `162392136`, `108604602`, `144008104` for HT0/HT1/HT2) fit inside
  `Uniform2752.SignSheet15.stageLoss 0..3`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest Alias29.SearchCost
open ShrincsGolfCandidate.Match
open Uniform2754.Calls (Width)
open Uniform2752.SignSheet15
  (priceQ widthBlocks stageLoss blockRate_pow_le_priceQ)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-! ## 1. Unconditional Owner ideal search price bound (`SignerFreshArrays2752.md`) -/

/-- Fixed owner leaf-build + ring blocks before the search (`780143`, `793974`, `807293`). -/
def ownerFixedBlocks : Width → ℕ
  | .w16 => 780143
  | .w32 => 793974
  | .w64 => 807293

theorem ownerFixed_add_fee (w : Width) :
    ownerFixedBlocks w + 97 + Uniform2752.StrictCalls.fee w = widthBlocks (widthIndex w) := by
  cases w <;> decide

private theorem shortage_loss_nonneg :
    ∀ (n : ℕ) (xs : List (ℕ × ℕ)), 0 ≤ Uniform2754.Shortage.loss n xs
  | _, [] => le_rfl
  | n, (b, m) :: xs => by
    unfold Uniform2754.Shortage.loss
    have h1 : 0 ≤ Uniform2754.Shortage.short b m n := by
      unfold Uniform2754.Shortage.short pT pr
      exact Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
    have h2 : 0 ≤ Uniform2754.Shortage.loss m xs := shortage_loss_nonneg m xs
    linarith

theorem shortage_bill_nonneg (u : ℕ) : 0 ≤ Uniform2754.Shortage.bill u := by
  unfold Uniform2754.Shortage.bill
  have h1 := shortage_loss_nonneg 722181 (Uniform2754.Shortage.profile u)
  positivity

/-- **Owner ideal search bound (`SignerFreshArrays2752.md`, 0 extra premises)**:
for every width `w ∈ {w16, w32, w64}`, multiplying `Uniform2752OwnerTables.ownerPrice w`
by `R ^ (ownerFixedBlocks w + 97)` bounds the good-tape owner work moment by
`zWidth w * ((CountScreen.data 0).multiplier : ℝ) / 10^10`. -/
theorem owner_ideal_bound (w : Width)
    {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] [Nonempty V]
    (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (acc : V → Bool)
    (bal : ∀ b ≤ 9, Bal fun v => res b (π v))
    (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) =
      ((Uniform2754.Alt131.KH * Uniform2752.StrictGate.NSs : ℕ) : ℝ) / Tt) :
    blockRate BUDGET_SIGN ^ (ownerFixedBlocks w + 97) *
      Uniform2754.Weighted.offered π res Uniform2754.Owner.ftsWeight acc
        (blockRate BUDGET_SIGN) (Uniform2754.Calls.shape w)
        (Uniform2754.Calls.limits w).length ≤
    zWidth w * ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10 ^ 10 := by
  have hR0 : 0 ≤ blockRate BUDGET_SIGN := zero_le_one.trans (blockRate_one _)
  have hp := Uniform2752.OwnerTables.ownerPrice w π res acc bal hx
  have hbill0 : 0 ≤ Uniform2754.Shortage.bill w.owners *
      blockRate BUDGET_SIGN ^ (722181 + Uniform2754.Calls.cost (Uniform2754.Calls.search w)) :=
    mul_nonneg (shortage_bill_nonneg w.owners) (pow_nonneg hR0 _)
  have hR_eq : Uniform2754.Calls.R = blockRate BUDGET_SIGN := rfl
  have hsr : (Uniform2752.StrictCalls.S.Sr 0 : ℝ) =
      ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10 ^ 10 := by
    unfold Uniform2752.Service.TariffRerun.Sheet.Sr
    norm_num [Uniform2752.Service.TariffRerun.Strict2752.strict2752,
      Uniform2752.Bridge.strict, Uniform2752.CountScreen.data]
  rw [hR_eq, hsr] at hp
  have hoff : Uniform2754.Weighted.offered π res Uniform2754.Owner.ftsWeight acc
      (blockRate BUDGET_SIGN) (Uniform2754.Calls.shape w)
      (Uniform2754.Calls.limits w).length ≤
      (((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10 ^ 10) *
        blockRate BUDGET_SIGN ^ Uniform2752.StrictCalls.fee w := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hoff (pow_nonneg hR0 (ownerFixedBlocks w + 97))
  have hpow : blockRate BUDGET_SIGN ^ widthBlocks (widthIndex w) ≤ zWidth w := by
    unfold zWidth
    exact blockRate_pow_le_priceQ (by cases w <;> decide)
  have hexp : blockRate BUDGET_SIGN ^ (ownerFixedBlocks w + 97) *
      blockRate BUDGET_SIGN ^ Uniform2752.StrictCalls.fee w =
      blockRate BUDGET_SIGN ^ widthBlocks (widthIndex w) := by
    rw [← pow_add, ownerFixed_add_fee w]
  calc
    blockRate BUDGET_SIGN ^ (ownerFixedBlocks w + 97) *
        Uniform2754.Weighted.offered π res Uniform2754.Owner.ftsWeight acc
          (blockRate BUDGET_SIGN) (Uniform2754.Calls.shape w)
          (Uniform2754.Calls.limits w).length
        ≤ blockRate BUDGET_SIGN ^ (ownerFixedBlocks w + 97) *
          ((((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10 ^ 10) *
            blockRate BUDGET_SIGN ^ Uniform2752.StrictCalls.fee w) := hmul
    _ = blockRate BUDGET_SIGN ^ widthBlocks (widthIndex w) *
          ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10 ^ 10 := by
          rw [← hexp]; ring
    _ ≤ zWidth w * ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10 ^ 10 := by
          gcongr

/-! ## 2. Exact repeat-pair and shortage defect allowances (`SignerFreshArrays2752.md`) -/

/-- Exact single-list repeat pair counts for the three owner widths (`SignerFreshArrays2752.md`). -/
def repeatPairsOwner : Width → ℕ
  | .w16 => 173341810
  | .w32 => 171714530
  | .w64 => 172077378

/-- Exact single-list repeat pair counts for HT0, HT1, HT2 (`SignerFreshArrays2752.md`). -/
def repeatPairsHT : Fin 3 → ℕ
  | ⟨0, _⟩ => 162392136
  | ⟨1, _⟩ => 108604602
  | ⟨2, _⟩ => 144008104

theorem owner_shortage_le (w : Width) :
    Uniform2754.Shortage.bill w.owners ≤ (39 : ℝ) / 2 ^ 36 := by
  cases w with
  | w16 => exact Uniform2754.Shortage.bill16
  | w32 => exact Uniform2754.Shortage.bill32.trans (by norm_num)
  | w64 => exact Uniform2754.Shortage.bill64.trans (by norm_num)

theorem owner_loss_allowance_le (w : Width) :
    (39 : ℚ) / 2 ^ 36 + (repeatPairsOwner w : ℚ) / 2 ^ 119 ≤ stageLoss 0 := by
  cases w <;> decide +kernel

theorem ht0_loss_allowance_le :
    (1 : ℚ) / 2 ^ 33 + (repeatPairsHT 0 : ℚ) / 2 ^ 119 ≤ stageLoss 1 := by
  decide +kernel

theorem ht1_loss_allowance_le :
    (1 : ℚ) / 2 ^ 38 + (repeatPairsHT 1 : ℚ) / 2 ^ 119 ≤ stageLoss 2 := by
  decide +kernel

theorem ht2_loss_allowance_le :
    (1 : ℚ) / 2 ^ 44 + (repeatPairsHT 2 : ℚ) / 2 ^ 119 ≤ stageLoss 3 := by
  decide +kernel

#print axioms ownerFixed_add_fee
#print axioms shortage_bill_nonneg
#print axioms owner_ideal_bound
#print axioms owner_shortage_le
#print axioms owner_loss_allowance_le
#print axioms ht0_loss_allowance_le
#print axioms ht1_loss_allowance_le
#print axioms ht2_loss_allowance_le

end
end Alias29.U2752.LogCap.Price

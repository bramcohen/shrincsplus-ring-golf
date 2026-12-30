import Uniform2754ChainRimBook

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open _root_.Uniform2754.ChainRimPack
set_option autoImplicit false
set_option maxHeartbeats 1000000

set_option exponentiation.threshold 65536
set_option maxRecDepth 6000

theorem emptyLimb {A : Catalogue} {u : ℕ} (ok : Listed A u 8 1) (x : Fin 16) :
    wordLimb ((A x).read false 0) (0+_root_.Uniform2754.ChainRimPack.cell 0 0 0) = 2025 := by
  rw [Bucket.limb _ (ok x) (Or.inr rfl)
    (q:=0) (j:=0) (k:=0) (l:=0) (t:=0) (by decide) rfl le_rfl false (by simp)]
  simp only [Profile.packed, _root_.Uniform2754.ChainRimPack.Row.number, pow_zero, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  rfl

theorem emptyRank {A : Catalogue} {u : ℕ} (ok : Listed A u 8 1) (v : Fin 16) :
    finalCost A 8 (2^500) 0 0 0 0 v =
      if v.val = 15 then 2^500 else 0 := by
  have h : ∀ w : Fin 16, upwards
      (((List.finRange 16).map fun x =>
        mixSign w x * (2025:ℤ)).sum)
      2025 (2^500) = if w.val = 15 then 2^500 else 0 := by decide +kernel
  rw [finalCost, numerator, signedAt]
  simp only [emptyLimb ok]
  exact h v

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim

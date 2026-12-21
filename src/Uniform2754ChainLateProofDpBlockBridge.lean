import Uniform2754ChainLateProofDpSmallMasks
import Uniform2754ChainLateProofDpEvaluate

/-! Specialize a block-price identity to a complete eligibility history. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
open Contacts Finset CensusDp Alive.RankMask
noncomputable section
variable {n j : ℕ} {A : ℕ → Finset (Fin n)}
    {price : List ℕ → List ℕ → ℕ → Bool → ℚ}

def BlockIdentity (n : ℕ) (price : List ℕ → List ℕ → ℕ → Bool → ℚ) : Prop :=
  ∀ (l d : List ℕ) (t : ℕ) (last : Bool) (b : Fin 11), t/4 = b.val →
    ∀ mask : Fin n → Finset (Fin 4),
      (∀ m ∈ l ++ d, m < 16) →
      failWord t last < 16 →
      clearBits (coveredDates (l ++ d)) (failWord t last) < 16 →
      ((l ++ d).map unpack).Perm ((univ.filter fun i => mask i ≠ ∅).toList.map mask) →
      price l d t last = Alive.RankMask.price (digitTest b.val) mask
        (unpack (clearBits (coveredDates (l ++ d)) (failWord t last))) (unpack (failWord t last))

theorem prices_of_blocks (hj : j < 44) (off : ∀ u > j, A u = ∅)
    (ok : BlockIdentity n price) : Prices j A price := by
  intro t hi endAt l d h
  let b : Fin 11 := ⟨t/4,by omega⟩
  have eq : t/4 = b.val := rfl
  rw [ok l d t _ b eq _ (masks_small h) (failure_small _ _) (required_small h _)
      (unroll_block eq endAt off h),
    price_dates eq hi endAt off h,fail_dates eq hi endAt,
    closeCost,dif_pos (by omega : t/4 < 11),if_pos endAt]
  rfl

#print axioms prices_of_blocks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover

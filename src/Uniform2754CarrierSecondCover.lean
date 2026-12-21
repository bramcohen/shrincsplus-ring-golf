import Uniform2754CarrierProductCover
import Uniform2754CarrierSecondBin

/-! Pay the live shapes of the second roll from separate rank and slot
bounds, using a distinct menu position for each contributing mask. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section

structure PriorProducts (α : Type) (T : Table) (H k i x b : ℕ) (w : Block) (rs : List SecondMenu) where
  masks : Finset α
  rank : α → ℚ
  slots : α → ℚ
  pick : masks → Fin rs.length
  inj : Function.Injective pick
  active : ∀ m, priorApplicable T H k i x b w (rs.get (pick m))
  rankScale : α → ℕ
  slotScale : α → ℕ
  scale : ∀ m ∈ masks, rankScale m + slotScale m = 672
  nonneg : ∀ m ∈ masks, 0 ≤ slots m
  rank_bound : ∀ m : masks,
    rank m.val * 2^(rankScale m.val) ≤ (rs.get (pick m)).weights i
  slot_bound : ∀ m : masks, let r := rs.get (pick m)
    slots m.val * 2^(slotScale m.val) ≤
      bucket (_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) w.marks w.early w.returns

theorem prior_products_le {α : Type} {T : Table} {H k i x b : ℕ} {w : Block} {rs : List SecondMenu}
    (c : PriorProducts α T H k i x b w rs) :
    (∑ m ∈ c.masks, c.rank m * c.slots m) * 2^672 ≤
      (rs.map (priorBucket T H k i x b w)).sum := by
  rw [sum_mul]
  refine ranked_sum _ _ _ _ ?_ c.pick c.inj ?_
  · intro r
    unfold priorBucket
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  · intro m
    rw [priorBucket,if_pos (c.active m),← c.scale m.val m.property,pow_add,mul_mul_mul_comm]
    exact mul_le_mul (c.rank_bound m) (c.slot_bound m)
      (mul_nonneg (c.nonneg m.val m.property) (pow_nonneg (by norm_num) _)) (Nat.cast_nonneg _)

theorem prior_products_roll {α : Type} {n H k K j y q : ℕ} {rs : List SecondMenu}
    (m : ℕ) (B : Census → Shape → ℚ) (T : Table) (nn : good T)
    (support : ∀ p ∈ censusesUpTo m, T p ≠ 0 → ∃ i x b, p = prior i x b)
    (shape : (rs.map asRanked).all (shaped n k K) = true)
    (cover : ∀ i x b, prior i x b ∈ censusesUpTo m → T (prior i x b) ≠ 0 →
      ∀ σ ∈ shapesUpTo m, 0 < B (prior i x b) σ →
        lane false (unitOf σ) (prior i x b) ⟨k,K-k,j,y,0⟩ ≠ 0 →
        ∃ c : PriorProducts α T H k i x b (unitOf σ) rs,
          B (prior i x b) σ ≤ ∑ a ∈ c.masks, c.rank a * c.slots a)
    (paid : SecondMenu.cost H j y rs ≤ q) :
    roll ((binTable m B).step 28) T ⟨k,K-k,j,y,0⟩ ≤ (q : ℚ) / 2^816 := by
  refine second_bin m B T nn support shape ?_ paid
  intro i x b mem live σ hs pos hit
  obtain ⟨c,h⟩ := cover i x b mem live σ hs pos hit
  exact (mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num) _)).trans (prior_products_le c)

#print axioms prior_products_roll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool

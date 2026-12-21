import Uniform2754CarrierThirdShared
import Uniform2754CarrierProductCover

/-! Certify the common price table on the contributing masks of one
band. Distinct masks are billed to distinct raw menu entries. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section

structure Products (α : Type) (T : Table) (L k i x b c : ℕ) (w : Block) (rs : List ThirdMenu) where
  masks : Finset α
  rank : α → ℚ
  slots : α → ℚ
  pick : masks → Fin rs.length
  inj : Function.Injective pick
  active : ∀ m, applies T L k i x b c w (rs.get (pick m))
  rankScale : α → ℕ
  slotScale : α → ℕ
  scale : ∀ m ∈ masks, rankScale m + slotScale m = 672
  nonneg : ∀ m ∈ masks, 0 ≤ slots m
  rank_bound : ∀ m : masks,
    rank m.val * 2^(rankScale m.val) ≤ (rs.get (pick m)).weights i
  slot_bound : ∀ m : masks, let r := rs.get (pick m)
    slots m.val * 2^(slotScale m.val) ≤
      bucket (_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) w.marks w.early w.returns

theorem products_le {α : Type} {T : Table} {L k i x b c : ℕ} {w : Block} {rs : List ThirdMenu}
    (pay : Products α T L k i x b c w rs) :
    (∑ m ∈ pay.masks, pay.rank m * pay.slots m) * 2^672 ≤
      (rs.map (bucketMass T L k i x b c w)).sum := by
  rw [sum_mul]
  refine OnePool.ranked_sum _ _ _ _ ?_ pay.pick pay.inj ?_
  · intro r
    unfold bucketMass
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  · intro m
    rw [bucketMass,if_pos (pay.active m),← pay.scale m.val m.property,pow_add,mul_mul_mul_comm]
    exact mul_le_mul (pay.rank_bound m) (pay.slot_bound m)
      (mul_nonneg (pay.nonneg m.val m.property) (pow_nonneg (by norm_num) _)) (Nat.cast_nonneg _)

theorem products_cover {α : Type} (d : BandData) (m : ℕ) (T : Table) (W : Prices)
    (cover : ∀ a ∈ bands d.h d.lo d.hi, ∀ z ∈ targets d.k d.h a,
      ∀ i x b c, state i x b c ∈ censusesUpTo m → T (state i x b c) ≠ 0 →
      ∀ σ ∈ shapesUpTo m, 0 < W (state i x b c) σ →
        lane false (unitOf σ) (state i x b c) z ≠ 0 →
        ∃ pay : Products α T d.L d.k i x b c (unitOf σ) (d.rows a),
          W (state i x b c) σ ≤ ∑ u ∈ pay.masks, pay.rank u * pay.slots u) :
    d.covered m T W := by
  intro a ha z hz i x b c mem live σ hs pos hit
  obtain ⟨pay,le⟩ := cover a ha z hz i x b c mem live σ hs pos hit
  exact (mul_le_mul_of_nonneg_right le (pow_nonneg (by norm_num) _)).trans (products_le pay)

#print axioms products_cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool

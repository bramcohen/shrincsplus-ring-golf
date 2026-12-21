import Uniform2754CarrierFourthBin
import Uniform2754CarrierProductCover

/-! Certify the common price table on the contributing masks of one
band. Distinct masks are billed to distinct raw menu entries. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section

structure Products (α : Type) (k u : ℕ) (lo hi : ℕ → ℕ) (p : Census) (w : Block) (rs : List FourthMenu) where
  masks : Finset α
  rank : α → ℚ
  slots : α → ℚ
  pick : masks → Fin rs.length
  inj : Function.Injective pick
  active : ∀ m, applies k u lo hi p w (rs.get (pick m))
  rankScale : α → ℕ
  slotScale : α → ℕ
  scale : ∀ m ∈ masks, rankScale m + slotScale m = 672
  nonneg : ∀ m ∈ masks, 0 ≤ slots m
  rank_bound : ∀ m : masks,
    rank m.val * 2^(rankScale m.val) ≤ (rs.get (pick m)).weights p.centers
  slot_bound : ∀ m : masks, let r := rs.get (pick m)
    slots m.val * 2^(slotScale m.val) ≤
      bucket (_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) w.marks w.early w.returns

theorem products_le {α : Type} {k u : ℕ} {lo hi : ℕ → ℕ} {p : Census} {w : Block} {rs : List FourthMenu}
    (pay : Products α k u lo hi p w rs) :
    (∑ m ∈ pay.masks, pay.rank m * pay.slots m) * 2^672 ≤
      (rs.map (bucketMass k u lo hi p w)).sum := by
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

theorem products_cover {α : Type} (m k u a b : ℕ) (lo hi : ℕ → ℕ) (rs : List FourthMenu)
    (T : Table) (W : Prices)
    (cover : ∀ z ∈ states k u a b, ∀ p ∈ censusesUpTo m, T p ≠ 0 →
      ∀ σ ∈ shapesUpTo m, 0 < W p σ → lane false (unitOf σ) p z ≠ 0 →
        ∃ pay : Products α k u lo hi p (unitOf σ) rs,
          W p σ ≤ ∑ j ∈ pay.masks, pay.rank j * pay.slots j) :
    Covers m k u a b lo hi W T rs := by
  intro z hz p mem live σ hs pos hit
  obtain ⟨pay,le⟩ := cover z hz p mem live σ hs pos hit
  exact (mul_le_mul_of_nonneg_right le (pow_nonneg (by norm_num) _)).trans (products_le pay)

theorem lower {m k u a b : ℕ} {lo hi : ℕ → ℕ} {rs : List FourthMenu} {T : Table} {W U : Prices}
    (paid : Covers m k u a b lo hi U T rs)
    (le : ∀ p ∈ censusesUpTo m, T p ≠ 0 → ∀ σ ∈ shapesUpTo m,
      (∃ z ∈ states k u a b, lane false (unitOf σ) p z ≠ 0) → W p σ ≤ U p σ) :
    Covers m k u a b lo hi W T rs := by
  intro z hz p mem live σ hs pos hit
  have sub := le p mem live σ hs ⟨z,hz,hit⟩
  exact (mul_le_mul_of_nonneg_right sub (by norm_num : (0:ℚ) ≤ 2^672)).trans
    (paid z hz p mem live σ hs (pos.trans_le sub) hit)

#print axioms products_cover
#print axioms lower
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth

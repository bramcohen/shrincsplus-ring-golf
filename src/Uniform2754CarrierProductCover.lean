import Uniform2754CarrierQuotedTable

/-! Match the contributing masks to distinct paid list positions.
Rank and slot bounds may split the binary scale differently per mask. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section

theorem ranked_sum {α β : Type} (s : Finset α) (v : α → ℚ)
    (rs : List β) (cost : β → ℚ) (nn : ∀ r, 0 ≤ cost r)
    (pick : s → Fin rs.length) (inj : Function.Injective pick)
    (h : ∀ m : s, v m.val ≤ cost (rs.get (pick m))) :
    (∑ m ∈ s, v m) ≤ (rs.map cost).sum := by
  classical
  rw [← sum_attach]
  calc
    _ ≤ ∑ m ∈ s.attach, cost (rs.get (pick m)) := sum_le_sum fun m _ => h m
    _ = ∑ i ∈ s.attach.image pick, cost (rs.get i) := by rw [sum_image inj.injOn]
    _ ≤ ∑ i : Fin rs.length, cost (rs.get i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => nn _
    _ = _ := by
      rw [← List.sum_ofFn]
      have eq : List.ofFn (fun i => cost (rs.get i)) = rs.map cost := by
        simpa only [List.ofFn_get,Function.comp_def] using (List.map_ofFn (f:=rs.get) (g:=cost)).symm
      rw [eq]

structure Products (α : Type) (T : Table) (H k i b : ℕ) (w : Block) (rs : List Ranked) where
  masks : Finset α
  rank : α → ℚ
  slots : α → ℚ
  pick : masks → Fin rs.length
  inj : Function.Injective pick
  active : ∀ m, applicable T H k i b w (rs.get (pick m))
  rankScale : α → ℕ
  slotScale : α → ℕ
  scale : ∀ m ∈ masks, rankScale m + slotScale m = 672
  nonneg : ∀ m ∈ masks, 0 ≤ slots m
  rank_bound : ∀ m : masks,
    rank m.val * 2^(rankScale m.val) ≤ (rs.get (pick m)).weights i
  slot_bound : ∀ m : masks, let r := rs.get (pick m)
    slots m.val * 2^(slotScale m.val) ≤
      bucket (_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) w.marks w.early w.returns

theorem products_le {α : Type} {T : Table} {H k i b : ℕ} {w : Block} {rs : List Ranked}
    (c : Products α T H k i b w rs) :
    (∑ m ∈ c.masks, c.rank m * c.slots m) * 2^672 ≤
      (rs.map (bucketMass T H k i b w)).sum := by
  rw [sum_mul]
  refine ranked_sum _ _ _ _ ?_ c.pick c.inj ?_
  · intro r
    unfold bucketMass
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  · intro m
    rw [bucketMass,if_pos (c.active m),← c.scale m.val m.property,pow_add,mul_mul_mul_comm]
    exact mul_le_mul (c.rank_bound m) (c.slot_bound m)
      (mul_nonneg (c.nonneg m.val m.property) (pow_nonneg (by norm_num) _)) (Nat.cast_nonneg _)

theorem products_roll {α : Type} {n H k K j q : ℕ} {rs : List Ranked}
    (m : ℕ) (B : Census → Shape → ℚ) (T : Table) (nn : good T)
    (support : ∀ p ∈ censusesUpTo m, T p ≠ 0 → ∃ i b, p = terminal i b)
    (shape : rs.all (shaped n k K) = true)
    (cover : ∀ i b, terminal i b ∈ censusesUpTo m → T (terminal i b) ≠ 0 →
      ∀ σ ∈ shapesUpTo m, 0 < B (terminal i b) σ →
        lane true (unitOf σ) (terminal i b) ⟨k,K-k,j,0,0⟩ ≠ 0 →
        ∃ c : Products α T H k i b (unitOf σ) rs,
          B (terminal i b) σ ≤ ∑ a ∈ c.masks, c.rank a * c.slots a)
    (paid : Ranked.amount H j rs ≤ ((H.factorial * 256^H * q : ℕ) : ℚ)) :
    roll ((binTable m B).step 32) T ⟨k,K-k,j,0,0⟩ ≤ (q : ℚ) / 2^768 := by
  refine bin_row m B T nn support shape ?_ paid
  intro i b mem live σ hs pos hit
  obtain ⟨c,h⟩ := cover i b mem live σ hs pos hit
  exact (mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num) _)).trans (products_le c)

#print axioms products_roll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool

import Uniform2754CarrierThirdBucket

/-! Hold one band fixed. A physical table can use any lower price
on the shapes visible to that band. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section
set_option maxHeartbeats 2000000

variable {n L k h lo hi : ℕ} {rows : ℕ → List ThirdMenu}

theorem supply_cap (Φ : Supply) (T : Table) (le : h ≤ L) (nn : good T)
    (support : ∀ p ∈ Φ.source, T p ≠ 0 → ∃ i x b c, p = state i x b c)
    (shape : validRows n k h lo hi rows = true)
    (pay : ∀ a ∈ bands h lo hi, ∀ z ∈ targets k h a,
      ∀ i x b c, state i x b c ∈ Φ.source → T (state i x b c) ≠ 0 →
      ∀ row ∈ Φ.rows (state i x b c),
        lane false (unitOf row.1) (state i x b c) z ≠ 0 →
        rowMass (Φ.rows (state i x b c)) row.1 * 2^672 ≤
          ((rows a).map (bucketMass T L k i x b c (unitOf row.1))).sum)
    (s t : ℕ) (cap : ℚ)
    (paid : _root_.Uniform2754.CarrierThird.grid L h lo hi rows s t / (3^h * 2^816) ≤ cap) :
    tableMoment (roll (Φ.step 24) T) k h lo hi s t ≤ cap := by
  refine moment_cover (Φ.step 24) T le nn shape ?_ s t cap paid
  intro a ha z hz p hp live
  have mem : p ∈ Φ.source := List.mem_toFinset.mp hp
  obtain ⟨i,x,b,c,rfl⟩ := support p mem live
  refine mass_entry (Φ.step 24) rfl T L z (List.all_eq_true.mp shape a ha) _ hp ?_
  intro w hw hit
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hw
  change menuMass ((Φ.rows (state i x b c)).map rowBlock) row.1 * 2^672 ≤
    rawMass T L k (state i x b c) (rows a) (shapeOf (unitOf row.1))
  rw [rowBlockMass,state_mass]
  exact pay a ha z hz i x b c mem live row hrow hit

def Covers (m L k h lo hi : ℕ) (B : Census → Shape → ℚ)
    (T : Table) (rows : ℕ → List ThirdMenu) :=
  ∀ a ∈ bands h lo hi, ∀ z ∈ targets k h a,
    ∀ i x b c, state i x b c ∈ censusesUpTo m → T (state i x b c) ≠ 0 →
    ∀ σ ∈ shapesUpTo m, 0 < B (state i x b c) σ →
      lane false (unitOf σ) (state i x b c) z ≠ 0 →
      B (state i x b c) σ * 2^672 ≤
        ((rows a).map (bucketMass T L k i x b c (unitOf σ))).sum

theorem bin_cap (m : ℕ) (B : Census → Shape → ℚ) (T : Table) (le : h ≤ L) (nn : good T)
    (support : ∀ p ∈ censusesUpTo m, T p ≠ 0 → ∃ i x b c, p = state i x b c)
    (shape : validRows n k h lo hi rows = true)
    (pay : Covers m L k h lo hi B T rows)
    (s t : ℕ) (cap : ℚ)
    (paid : _root_.Uniform2754.CarrierThird.grid L h lo hi rows s t / (3^h * 2^816) ≤ cap) :
    tableMoment (roll ((binTable m B).step 24) T) k h lo hi s t ≤ cap := by
  refine supply_cap (binTable m B) T le nn support shape ?_ s t cap paid
  intro a ha z hz i x b c mem live row hr hit
  obtain ⟨σ,hσ,rfl⟩ := List.mem_map.mp hr
  dsimp only [binTable]
  rw [OnePool.single_shape _ _ _ (OnePool.shapes_distinct m),if_pos hσ]
  by_cases pos : 0 < B (state i x b c) σ
  · rw [max_eq_left pos.le]
    exact pay a ha z hz i x b c mem live σ hσ pos hit
  · rw [max_eq_right (le_of_not_gt pos),zero_mul]
    apply List.sum_nonneg
    intro v hv
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
    unfold bucketMass
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl

def quote (L k : ℕ) (T : Table) (rows : ℕ → List ThirdMenu) (p : Census) (σ : Shape) :=
  let w := unitOf σ
  ((rows (w.fresh+w.early)).map (bucketMass T L k p.centers p.a p.b p.c w)).sum / 2^672

theorem quote_covers (m L k h lo hi : ℕ) (T : Table) (rows : ℕ → List ThirdMenu) :
    Covers m L k h lo hi (quote L k T rows) T rows := by
  intro a ha z hz i x b c _ _ σ _ _ hit
  have az : z.a = a := ((mem_targets k h a z).mp hz).2.1
  have eq : (unitOf σ).fresh+(unitOf σ).early = a := by
    by_contra bad
    apply hit
    rw [lane]
    refine sum_eq_zero fun j _ => sum_eq_zero fun l _ => ?_
    have miss : changed false (unitOf σ) (state i x b c) j l ≠ z :=
      fun e => bad ((congrArg Census.a e).trans az)
    simp [advance,miss]
  simp only [quote,eq,state,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0))]
  exact le_rfl

#print axioms quote_covers
#print axioms bin_cap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool

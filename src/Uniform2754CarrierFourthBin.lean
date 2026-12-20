import Uniform2754CarrierFourthBucket

/-! At day 20 the incoming table may carry mass in all four census
coordinates. Each live shape is compared only in its demand group. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section
set_option maxHeartbeats 2400000

variable {n k u a b : ℕ} {lo hi : ℕ → ℕ} {rs : List FourthMenu}

theorem supply_cap (Φ : Supply) (T : Table) (nn : good T)
    (shape : rs.all (valid n k u a b) = true)
    (prior : ∀ r ∈ rs, Paid T r (k+u) (lo r.group) (hi r.group))
    (pay : ∀ z ∈ states k u a b, ∀ p ∈ Φ.source, T p ≠ 0 →
      ∀ r ∈ Φ.rows p, lane false (unitOf r.1) p z ≠ 0 →
        rowMass (Φ.rows p) r.1 * 2^672 ≤
          (rs.map (bucketMass k u lo hi p (unitOf r.1))).sum)
    (y : ℕ) (cap : ℚ) (paid : FourthMenu.row (k+u) (min u b) y rs / 2^816 ≤ cap) :
    (output (states k u a b) (roll (Φ.step 20) T)).coeff y ≤ cap := by
  refine table_cap T _ n k u a b lo hi y rs shape prior ?_ cap paid
  intro z hz
  refine row_cover (Φ.step 20) T nn lo hi z shape ?_
  intro p hp live
  have mem : p ∈ Φ.source := List.mem_toFinset.mp hp
  refine mass_entry (Φ.step 20) rfl lo hi z shape p hp ?_
  intro w hw hit
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
  change menuMass ((Φ.rows p).map rowBlock) r.1 * 2^672 ≤
    rawMass k u lo hi p rs (shapeOf (unitOf r.1))
  rw [rowBlockMass,state_mass]
  exact pay z hz p mem live r hr hit

abbrev Prices := Census → Shape → ℚ

def Covers (m k u a b : ℕ) (lo hi : ℕ → ℕ) (B : Prices) (T : Table) (rs : List FourthMenu) :=
  ∀ z ∈ states k u a b, ∀ p ∈ censusesUpTo m, T p ≠ 0 →
    ∀ σ ∈ shapesUpTo m, 0 < B p σ → lane false (unitOf σ) p z ≠ 0 →
      B p σ * 2^672 ≤ (rs.map (bucketMass k u lo hi p (unitOf σ))).sum

theorem bin_cap (m : ℕ) (B : Prices) (T : Table) (nn : good T)
    (shape : rs.all (valid n k u a b) = true)
    (prior : ∀ r ∈ rs, Paid T r (k+u) (lo r.group) (hi r.group))
    (pay : Covers m k u a b lo hi B T rs)
    (y : ℕ) (cap : ℚ) (paid : FourthMenu.row (k+u) (min u b) y rs / 2^816 ≤ cap) :
    (output (states k u a b) (roll ((binTable m B).step 20) T)).coeff y ≤ cap := by
  refine supply_cap (binTable m B) T nn shape prior ?_ y cap paid
  intro z hz p mem live r hr hit
  obtain ⟨σ,hσ,rfl⟩ := List.mem_map.mp hr
  dsimp only [binTable]
  rw [OnePool.single_shape _ _ _ (OnePool.shapes_distinct m),if_pos hσ]
  by_cases pos : 0 < B p σ
  · rw [max_eq_left pos.le]
    exact pay z hz p mem live σ hσ pos hit
  · rw [max_eq_right (le_of_not_gt pos),zero_mul]
    apply List.sum_nonneg
    intro v hv
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
    unfold bucketMass
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl

def quote (k u : ℕ) (lo hi : ℕ → ℕ) (rs : List FourthMenu) : Prices :=
  fun p σ => (rs.map (bucketMass k u lo hi p (unitOf σ))).sum / 2^672

theorem quote_covers (m k u a b : ℕ) (lo hi : ℕ → ℕ) (T : Table) (rs : List FourthMenu) :
    Covers m k u a b lo hi (quote k u lo hi rs) T rs := by
  intro z _ p _ _ σ _ _ _
  rw [quote,div_mul_cancel₀ _ (by positivity)]

#print axioms bin_cap
#print axioms quote_covers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth

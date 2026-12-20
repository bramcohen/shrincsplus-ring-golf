import Uniform2754CarrierBinRow

/-! Every shape determines its only possible output rank row. Quote
the checked raw price on the live part of the table and allow an
arbitrary completion on cells never read by a supported target. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section

def rankKey (σ : Shape) := σ.1 + (σ.2.1 + σ.2.2.2.2.1)

theorem rankKey_hit {i b k K j : ℕ} {σ : Shape} (hk : k ≤ K)
    (hit : lane true (unitOf σ) (terminal i b) ⟨k,K-k,j,0,0⟩ ≠ 0) :
    σ.1 = k ∧ rankKey σ = K := by
  by_contra h
  apply hit
  apply off
  simp only [target,unitOf,Census.mk.injEq]
  unfold rankKey at h
  omega

def needed (H : ℕ) (T : Table) (p : Census) (σ : Shape) :=
  T p ≠ 0 ∧ ∃ j, rankKey σ+j ≤ H ∧
    lane true (unitOf σ) p ⟨σ.1,rankKey σ-σ.1,j,0,0⟩ ≠ 0

abbrev Rows := ℕ → ℕ → List Ranked

open scoped Classical in
def quoted (H : ℕ) (T : Table) (R : Rows) (other : Census → Shape → ℚ)
    (p : Census) (σ : Shape) :=
  if needed H T p σ then
    ((R (rankKey σ) σ.1).map (bucketMass T H σ.1 p.centers p.b (unitOf σ))).sum / 2^672
  else other p σ

theorem quoted_roll {n H k K j q : ℕ} (m : ℕ) (T : Table) (R : Rows)
    (other : Census → Shape → ℚ) (nn : good T)
    (support : ∀ p ∈ censusesUpTo m, T p ≠ 0 → ∃ i b, p = terminal i b)
    (hk : k ≤ K) (hj : K+j ≤ H)
    (shape : (R K k).all (shaped n k K) = true)
    (paid : Ranked.amount H j (R K k) ≤ ((H.factorial * 256^H * q : ℕ) : ℚ)) :
    roll ((binTable m (quoted H T R other)).step 32) T ⟨k,K-k,j,0,0⟩ ≤
      (q : ℚ) / 2^768 := by
  refine bin_row m _ T nn support shape ?_ paid
  intro i b _ live σ _ _ hit
  obtain ⟨hs,he⟩ := rankKey_hit hk hit
  have take : needed H T (terminal i b) σ := by
    refine ⟨live,j,by rwa [he],?_⟩
    rw [hs,he]
    exact hit
  rw [quoted,if_pos take,he,hs,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]
  exact le_rfl

#print axioms quoted_roll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool

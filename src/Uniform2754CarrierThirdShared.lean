import Uniform2754CarrierThirdBin

/-! A band can complete its quote arbitrarily on shapes that cannot
affect it. If each such completion is a physical upper bound, use
the least physical table on every band. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
open _root_.Uniform2754.CarrierDerivative
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section
open scoped Classical

abbrev Prices := Census → Shape → ℚ

structure BandData where
  L : ℕ
  k : ℕ
  h : ℕ
  lo : ℕ
  hi : ℕ
  rows : ℕ → List ThirdMenu

namespace BandData

def live (d : BandData) (m : ℕ) (T : Table) (p : Census) (σ : Shape) :=
  p ∈ censusesUpTo m ∧ T p ≠ 0 ∧ p.d = 0 ∧ σ ∈ shapesUpTo m ∧
    ∃ a ∈ bands d.h d.lo d.hi, ∃ z ∈ targets d.k d.h a, lane false (unitOf σ) p z ≠ 0

def complete (d : BandData) (m : ℕ) (T : Table) (other : Prices) : Prices :=
  fun p σ => if d.live m T p σ then quote d.L d.k T d.rows p σ else other p σ

def covered (d : BandData) (m : ℕ) (T : Table) (B : Prices) :=
  Covers m d.L d.k d.h d.lo d.hi B T d.rows

theorem lower {d : BandData} {m : ℕ} {T : Table} {B U : Prices}
    (paid : d.covered m T U) (le : ∀ p σ, d.live m T p σ → B p σ ≤ U p σ) :
    d.covered m T B := by
  intro a ha z hz i x b c mem used σ hs pos hit
  have sub := le (state i x b c) σ ⟨mem,used,rfl,hs,a,ha,z,hz,hit⟩
  exact (mul_le_mul_of_nonneg_right sub (by norm_num : (0:ℚ) ≤ 2^672)).trans
    (paid a ha z hz i x b c mem used σ hs (pos.trans_le sub) hit)

theorem complete_covers (d : BandData) (m : ℕ) (T : Table) (other : Prices) :
    d.covered m T (d.complete m T other) := by
  apply lower (U:=quote d.L d.k T d.rows) (quote_covers _ _ _ _ _ _ _ _)
  intro p σ hit
  rw [complete,if_pos hit]

/-- Instantiate valid with the physical BinBound predicate and least
with CarrierFinite.weight_le. Completions may differ across bands. -/
theorem shared {ι : Type*} (family : ι → BandData) (m : ℕ) (T : Table)
    (valid : Prices → Prop) (W : Prices)
    (least : ∀ U, valid U → ∀ p σ, W p σ ≤ U p σ)
    (each : ∀ j, ∃ other, valid ((family j).complete m T other)) :
    ∀ j, (family j).covered m T W := by
  intro j
  obtain ⟨other,ok⟩ := each j
  exact lower ((family j).complete_covers m T other) fun p σ _ => least _ ok p σ

#print axioms shared
end BandData
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool

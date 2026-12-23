import Uniform2754HighEndpointProfileRow
import Uniform2754ChainLateProofDpBill
import Uniform2754HighEndpointCensusRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Forest.Physical
namespace Link

open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section

/-- UNTESTED. `CensusMass` against the published per-profile masses `dpMass`, at every projected
cell and for every choice of `coarse`: the census is at most `dpMass` by `census_le_dpMass`
(dates 26 to 35 of `Cell` are in the range `12 <= j < 44` that lemma needs). Only the census
inequality; `ProfileFits` and the evaluation of `dpMass` are not touched. -/
theorem censusMass_of_dpMass (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop) (coarse : Profile → Bool) :
    CensusMass proj (fun k n j p => StopCover.dpMass k n j coarse p) := by
  intro k e j m hc hp hj p hpg
  have h12 : 12 ≤ j := by unfold Cell at hc; omega
  exact StopCover.census_le_dpMass k (Nat.succ_pos e) h12 hj coarse p hpg

#print axioms censusMass_of_dpMass

/-- UNTESTED. Monotonicity of the weighted total: if `census p <= mass p` on `grid n`, the census
row is at most half the `mass` total (a `sum_le_sum` against the non-negative quotes). -/
theorem censusRow_le_total (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44) (mass : Profile → ℚ)
    (hc : ∀ p ∈ _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.grid n, _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.census k hn hj p ≤ mass p) (d : ℕ) :
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.censusRow k hn hj d ≤ _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.total (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.grid n) mass k n j d / 2 := by
  have h : ∑ p ∈ _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.grid n, _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.census k hn hj p * (2 * p.quote k n j d) ≤
      ∑ p ∈ _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.grid n, mass p * (2 * p.quote k n j d) :=
    sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_right (hc p hp) (mul_nonneg (by norm_num) (p.quoteNN ..))
  unfold _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.censusRow _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.total
  linarith

#print axioms censusRow_le_total

/-- UNTESTED. `CensusRow` from a per-profile table: `CensusMass` and `ProfileFits` for the same
`mass` give the weighted census inequality, so a per-profile table and a row certificate both
feed `projectedSound_of_census`. -/
theorem censusRow_of_profiles (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (T : Fin 3 → ℕ → ℕ → ℚ) (M : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (mass : Fin 3 → ℕ → ℕ → Profile → ℚ)
    (a : CensusMass proj mass) (b : ProfileFits proj T M mass) : CensusRow proj T M := by
  intro k e j m hc hp hj d hd
  exact (mul_le_mul_of_nonneg_left
    (censusRow_le_total k (Nat.succ_pos e) hj (mass k (e+1) j) (a k e j m hc hp hj) d)
    (cellWeight_nonneg k e j)).trans (b k e j m hc hp d hd)

#print axioms censusRow_of_profiles
end
end Link
end Forest.Physical
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

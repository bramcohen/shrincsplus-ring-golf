import Uniform2754CarrierTerminalPair
import Uniform2754ChainRepairQuoted
import Uniform2754ChainRepairDotBound
import Uniform2754HighLoadCarrierRolled

/-! Connect the integer terminal test to the actual date-36 tariff.
On the triangle the cutoff H+1 always selects the certified late mode. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Polynomial Reentry.Partial Cover _root_.Uniform2754.CarrierTerminal
namespace Coins.Visits
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

def terminalCounts (j : ℕ) := if j=0 then 0 else endCount j

theorem terminalShape (h j : ℕ) (hj : j ≤ h) :
    (shapePoly h).coeff j = terminalCounts j := by
  rw [shapePoly,finsetSum_coeff,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · by_cases z : j=0 <;> simp [shapeTerm,z,terminalCounts]
  · intro k _ ne
    unfold shapeTerm
    split <;> simp [coeff_monomial,ne]

theorem terminalFare (m : ℕ) :
    (fun i l r => endFare i l (m+r)) = _root_.Uniform2754.CarrierTerminal.start invoice terminalCounts m := by
  funext i l r
  simp only [endFare,polyPrice,read_power terminalCounts shapePoly terminalShape]
  rfl

variable {H : ℕ} {W : Weights Set4}

theorem quoteTransition (checked : ∀ k j, k+j ≤ H → Checked (some 8) k j (W k j))
    (X : _root_.Uniform2754.CarrierTerminal.Fare) (k h : ℕ) (fit : k+h ≤ H) :
    quote (H+1) X k h = transition Finset.card W X k h := by
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  have sel : mode 8 (H+1) (k+j) = some 8 := if_pos (by omega)
  rw [certifiedDot 8 (H+1) (k+h) k j (W k j) (asAsk X)
    (by rw [sel]; exact checked _ _ (by omega)),sel]
  simp only [dot,pays,asAsk,show k+h-(k+j)=h-j by omega]

theorem terminalHi {R : _root_.Uniform2754.CarrierTerminal.Ranks Set4} (cap : ℕ → ℕ → ℕ)
    (checked : ∀ k j, k+j ≤ H → Checked (some 8) k j (W k j))
    (rk : RankBound H W R)
    (paid : ∀ k h, k+h ≤ H →
      result Finset.card R invoice terminalCounts k h ≤ cap k h * denominator * 2^928)
    (k h : ℕ) (fit : k+h ≤ H) :
    Account.CarrierRolled.endTable (Rolling.terminal k h) ≤ (cap k h : ℚ) / 2^96 := by
  let B := realMiddle Finset.card W invoice terminalCounts
  let E := fun a b : ℕ => (b.factorial : ℚ) * ((cap a b : ℚ) / 2^96)
  have ok : correct H E := by
    apply terminal H (H+1) B E
    · intro a b hab m _
      rw [terminalFare,quoteTransition checked _ _ _ hab]
      exact le_rfl
    · intro a b hab
      rw [quoteTransition checked _ _ _ hab]
      exact ⟨pair_le (fun M => by simpa using card_le_univ M) rk invoice terminalCounts
        a b hab _ (paid a b hab),by unfold E; positivity⟩
  change (if Rolling.terminal k h = Rolling.terminal k h then
    Account.CarrierPaid.endTariff k h / (h.factorial : ℚ) else 0) ≤ _
  rw [if_pos rfl,div_le_iff₀ (by positivity),mul_comm]
  exact max_le (ok k h fit).1 (ok k h fit).2

#print axioms terminalHi
end
end Coins.Visits
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

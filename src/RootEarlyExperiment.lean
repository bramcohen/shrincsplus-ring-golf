import RootEarlyFM
import ShrincsGolfCandidate.Bgs4.Ext2899.DetFMBridge2899

namespace Short2755.Primary.RootGame.Counter92
open Windows Coverage Credit RateAudit Finset
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {Msg D : Type} [Fintype Msg] [DecidableEq Msg]
abbrev Salt := ZMod (2^92)

def params (T : ℕ) (acc : ProbComp Bool) (dist : ProbComp D) (oth : ProbComp Bool) :
    Prm Salt D :=
  ⟨fun r i => r + (i : Salt), T, $ᵗ Salt, acc, dist, oth⟩

theorem rate (P : Prm Salt D) :
    (2 - P.accProb) / (Fintype.card Salt : ℝ≥0∞) ≤ ENNReal.ofReal (s : ℝ) := by
  have hcard : (Fintype.card Salt : ℝ≥0∞) = 2^92 := by
    rw [ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  apply le_trans (ENNReal.div_le_div_right tsub_le_self _)
  rw [hcard,← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [s]

variable (T : ℕ) (acc : ProbComp Bool) (dist : ProbComp D) (oth : ProbComp Bool)
    (adv : Adv Salt Msg D) (q l : ℕ)

theorem detached : DetFMHyp (params T acc dist oth) adv q l (ENNReal.ofReal (s : ℝ)) := by
  have h := detFMHyp_of_adaptiveEarlyHit (params T acc dist oth) 1
    (fun r i => by rw [nsmul_one];rfl)
    (fun r => by simp only [params,probOutput_uniformSample]) adv q l
  intro j
  exact (h j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le (rate _) _) bot_le)

variable {I : Type} [Fintype I] (μ : Law I) (n : I → ℕ)

/-- Equality only of the early count marginal, allowing arbitrary dependence on later scores. -/
def Marginal : Prop :=
  ∀ f : ℕ → ℚ, (∀ k, 0 ≤ f k) →
    ENNReal.ofReal (μ.ev (fun i => f (n i)) : ℝ) =
      expectedValue (detGame (params T acc dist oth) adv q l)
        (fun c => ENNReal.ofReal (f c.early.length : ℝ))

theorem moments (hm : Marginal T acc dist oth adv q l μ n) (j : ℕ) :
    μ.ev (fun i => ((n i).choose j : ℚ)) ≤ (q.choose j : ℚ)*s^j := by
  have hs : (0:ℝ) ≤ s := by norm_num [s]
  have he := hm (fun k => (k.choose j : ℚ)) (fun _ => by positivity)
  simp only [Rat.cast_natCast,ENNReal.ofReal_natCast] at he
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [he,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_pow hs]
  exact detached T acc dist oth adv q l j

#print axioms detached
#print axioms moments
end
end Short2755.Primary.RootGame.Counter92

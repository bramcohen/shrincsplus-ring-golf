import Alias29ExternalCap
import RootFundLimit
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
variable {K Msg B : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg] [Fintype B]
    (ν : Law K) (keys : K → Key) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => (fun k => Key.model (keys k))
local notation "G" => (fun k => Model.game (U k))
local notation "M" => (fun k => Model.m (U k))
local notation "T" => (fun k => Model.t (U k))
local notation "I" => Space G adv q (2^40) w
local notation "R" => trial ν G adv q (2^40) w
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
variable {g : Load.Grid B} (x : Load.TableLaw g) {c : Load.Charges} (y : Load.HighLaw c)
open _root_.Short2755.Primary.Grid.Join.Measure
def ceilingAt (q : ℕ) := if 100 ≤ q then CellChoice.Prefix.ceiling q else q*(99/100/2^127)
theorem shortPrice (hq : 1 ≤ q) (hu : q ≤ 380688)
    (h : Sm.avg ν keys (2^40+tightG.cap) ≤ 1/2/Grid.Join.Measure.scale) :
    q * Alt131.c + 20 * Sm.avg ν keys (q+8)+1/2^344 ≤ ceilingAt q := by
  have t : ((2^40+1024:ℕ):ℚ) * Sm.avg ν keys (q+8) ≤
      ((q+8:ℕ):ℚ) * 16 * Sm.avg ν keys (2^40+1024) := by
    rw [Sm.avg,Sm.avg,←RootGame.mul,←RootGame.mul]
    exact RootGame.mono ν fun k => folded (keys k) _ _ (by omega) (by omega)
  refine le_trans (b:=(q:ℚ)*(99/100/2^127)) ?_ ?_
  · have s := Grid.Join.Measure.scale_pos
    have m : (q:ℚ)+8 ≤ 9*q := by
      have b : (1:ℚ) ≤ q := by exact_mod_cast hq
      linarith
    change Sm.avg ν keys (2^40+1024) ≤ 1/2/Grid.Join.Measure.scale at h
    have v : (2^40+1024:ℚ) * Sm.avg ν keys (q+8) ≤ 9*q*16*(1/2/Grid.Join.Measure.scale) := by
      simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow] at t
      exact t.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m (by norm_num)) (by positivity)))
    have k : Alt131.c + 20*(9*16*(1/2/Grid.Join.Measure.scale)/(2^40+1024))+1/2^344 ≤ (99/100/2^127 : ℚ) :=
      by decide +kernel
    have m' : (1:ℚ) ≤ q := by exact_mod_cast hq
    linarith only [v,mul_le_mul_of_nonneg_left k (Nat.cast_nonneg q),m']
  · unfold ceilingAt
    split
    · exact (CellChoice.Prefix.ceilingIff _ _).mpr (CellChoice.Build.loadShort q (by assumption))
    · exact le_rfl

theorem allQueries (hi : q ≤ 2^127)
    {a d : ℚ} (total : a+d ≤ 22400) (hd : d ≤ 3200)
    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (reg : g.sumFee Load.directFee + reserve ≤ a/10^6)
    (hc : c.pooledCost + 2/10^16 ≤ d/10^6)
    (nx : ∀ k n b, 0 ≤ x.score k n b) (ny : ∀ k n b, 0 ≤ y.score k n b)
    (localPrice : ∀ k n b, regular k n b ≤ x.score k n b + y.score k n b)
     :
    risk ν G adv q (2^40) ≤ ENNReal.ofReal (ceilingAt q:ℝ) := by
  by_cases large : 380688 ≤ q
  · obtain ⟨z,hz,l,h⟩ : ∃ z ∈ tightTable, (z.lo ≤ q ∨ z = tightG) ∧ q ≤ z.hi := by
      by_cases early : q ≤ tightG.hi
      · exact ⟨tightG,by simp [tightTable],.inr rfl,early⟩
      obtain ⟨z,hz,l,h⟩ := tightCovered q
        ((show 761376 ≤ tightG.hi by decide +kernel).trans (Nat.lt_of_not_ge early).le) hi
      exact ⟨z,hz,.inl l,h⟩
    obtain ⟨r,hr⟩ := AllRows.coverage z hz
    obtain ⟨p,hp,hle⟩ := byTicket ν keys adv q z x y hr large l hz h total hd mean reg hc nx ny localPrice
    rw [ceilingAt,if_pos (show 100 ≤ q by omega)]
    exact hp.trans (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr
      ((CellChoice.Prefix.ceilingIff _ _).mpr hle)))
  · by_cases low : 1 ≤ q
    · have hw : tightG ∈ tightTable := by simp [tightTable]
      obtain ⟨r,hr⟩ := AllRows.coverage tightG hw
      have m := (withMean ν keys adv 380688 tightG x y hr le_rfl (.inr rfl) hw (by decide +kernel)
        total hd mean reg hc nx ny localPrice headerOK).1
      exact (Sm.capRisk q ν keys adv (by omega)).trans (ENNReal.ofReal_le_ofReal
        ((Rat.cast_le (K:=ℝ)).mpr (shortPrice ν keys q low (by omega) m)))
    · have e : q = 0 := by omega
      subst q
      unfold risk
      rw [sum_eq_zero]
      · exact bot_le
      intro i _
      rw [Sm.emptyGame,mul_zero]
#print axioms allQueries
end
end Short2755.Primary.RootGame.Alias29.External

-- rss41004

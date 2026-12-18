import Alias29ColumnStopped
import Uniform2754FinalUsable
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct
variable {f : Failures} (h : usable f) (a : SetData) {Msg : Type} [DecidableEq Msg] (u : Input) (adv : Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => sample (game a u) adv q (2^40) w
open Coverage Credit Shared Grid.Join.CoverageSplit
local notation "C" => tapeCount (2^26) (pass a u.t) (dist a u.t) u.oth adv q (2^40) w.cap

open Final2754

variable [Fintype Msg]
theorem postedPrice_main (he : (U).law.ev (early a u adv q w) ≤ earlyCharge a q w) :
    Stopped.posted (game a u) adv q ≤
      ENNReal.ofReal (cost a q w : ℝ) := by
  refine (Stopped.posted_le q (2^40) w (game a u) adv (.inl rfl)).trans (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr ?_))
  refine (RootGame.mono _ (g:=fun i =>
    q * (Alt131.c + Draw2754.acceptance * density a (history a u adv q w i)) + early a u adv q w i) ?_).trans ?_
  · intro i
    let z := history a u adv q w i
    obtain ⟨l,b,_⟩ := rates (game a u) z
    exact add_le_add ((Stopped.bounds l b q).2.trans
      (mul_le_mul_of_nonneg_left (fresh a u z) (Nat.cast_nonneg q))) le_rfl
  rw [RootGame.add,RootGame.mul,RootGame.add,RootGame.const,RootGame.mul,density_mean]
  exact add_le_add le_rfl he

theorem postedChoose (hi : q ≤ 2^127) :
    ∃ w, (q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q) ∧ 2^40+w.cap ≤ Weak.Nmax ∧
      Stopped.posted (game a u) adv q ≤
        ENNReal.ofReal (cost a q w : ℝ) := by
  by_cases small : q ≤ 2^48
  · refine ⟨Sm.w, fun h => by omega, by decide +kernel, postedPrice_main _ _ _ _ _ ?_⟩
    rw [earlyCharge,if_pos small]
    exact short _ _ _ _ _ rfl small
  obtain ⟨z,hz,l,h⟩ := tightCovered q (by omega) hi
  have := (PrefixMean.numeric z hz).1
  exact ⟨z,fun _ => ⟨hz,l⟩,by unfold Weak.Nmax; omega,
    postedPrice_main _ _ _ _ _ (reg _ _ _ _ _ hz (by omega) h)⟩
section
variable (n : ℕ)
def postedCharge := Stopped.posted (game (data h) u) adv q +
      ENNReal.ofReal ((1-(tries h u.t)^n : ℚ):ℝ)

theorem postedCharge_bound (hi : q ≤ 2^127) :
    ∃ w, (q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q) ∧ 2^40+w.cap ≤ Weak.Nmax ∧
      postedCharge h u adv q n ≤ ENNReal.ofReal (weakBill h q w u.t n : ℝ) := by
  obtain ⟨w,row,cap,postedPaid⟩ := postedChoose (data h) u adv q hi
  refine ⟨w,row,cap,(add_le_add postedPaid le_rfl).trans ?_⟩
  have m : 0 ≤ 1-(tries h u.t)^n := sub_nonneg.mpr
    (pow_le_one₀ (nonnegative _ _ _ _ _) (atMostOne _ _ _ _ _))
  rw [←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (cost_nn u.t _ _ _))
    (Rat.cast_nonneg.mpr m),←Rat.cast_add]
  exact le_rfl
end
#print axioms postedCharge_bound
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754

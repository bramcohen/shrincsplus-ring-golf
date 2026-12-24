import Uniform2754FinalSmall
import Uniform2754FinalPStrong
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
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
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct

def score {P : _root_.Alias29.U2754.DigestP.Point} (u : Spec P) (xs : List Answer) (j : Place) :=
  _root_.Alias29.U2754.DigestP.odds P u.m * u.m.law.wt j *
    volume (Census.tier j) (Wide.Scan2754P.gathered P xs j)

theorem fresh {P : _root_.Alias29.U2754.DigestP.Point} (u : Spec P) (xs : List Answer) :
    price u.game xs = max Alt131.c (∑ j, score u xs j) := by
  let f := fun j x => if Event.onSet (Census.tier j) (Wide.Scan2754P.gathered P xs j) x then (1:ℚ) else 0
  have hf (j x) : 0 ≤ f j x := by unfold f;split <;> norm_num
  have h : chance (Draw2754P.dist P u.m u.t) (Wide.Scan2754P.event P xs) =
      Draw2754P.conditionalDraw P u.m u.t f := by
    obtain ⟨lo,_,e⟩ := chance_ok (Draw2754P.dist P u.m u.t) (Wide.Scan2754P.event P xs)
    have hpos : 0 ≤ Draw2754P.conditionalDraw P u.m u.t f := by
      rw [Draw2754P.draw_eq]
      exact sum_nonneg fun j _ => mul_nonneg (u.m.law.pos j) (umean_nonneg (hf j))
    apply Rat.cast_injective (α:=ℝ)
    apply (ENNReal.ofReal_eq_ofReal_iff (Rat.cast_nonneg.mpr lo) (Rat.cast_nonneg.mpr hpos)).mp
    rw [e,←Draw2754P.law_draw P u.m u.t f hf]
    apply congrArg (expectedValue _)
    funext x
    by_cases v : Wide.Scan2754P.event P xs x
    · rw [ind_of v]
      unfold Wide.Scan2754P.event at v
      simp only [f,if_pos v,Rat.cast_one,ENNReal.ofReal_one]
    · rw [ind_of_not v]
      unfold Wide.Scan2754P.event at v
      simp only [f,if_neg v,Rat.cast_zero,ENNReal.ofReal_zero]
  change max Alt131.c (chance (Draw2754P.pass P u.m u.t) (· = true) *
    chance (Draw2754P.dist P u.m u.t) (Wide.Scan2754P.event P xs)) = _
  rw [Draw2754P.pass_prob,h,Draw2754P.draw_eq,Law.ev,mul_sum]
  simp only [score,volume,f,mul_assoc]

theorem price_batch {P : _root_.Alias29.U2754.DigestP.Point} (u : Spec P) (xs : List Answer) (j : Place) :
    score u xs j = Draw2754P.collect P
      (fun _ H => _root_.Alias29.U2754.DigestP.odds P u.m * u.m.law.wt j * share (Census.tier j) (H j))
      xs (fun _ => 0) default := by
  simp only [share_eq]
  exact (Wide.Scan2754P.collect_start P j
    (fun S => _root_.Alias29.U2754.DigestP.odds P u.m * u.m.law.wt j * volume (Census.tier j) S) xs).symm
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

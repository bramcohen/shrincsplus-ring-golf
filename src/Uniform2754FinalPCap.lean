-- Parametric twin of the old short-path statements; reached by Strong2754P.strongSchedule (short branch, via postedShortRaw).
import Uniform2754FinalPCases
import Uniform2754FinalPMean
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
local notation "w" => Sm.w
variable (P : _root_.Alias29.U2754.DigestP.Point) {d B : ℚ} (F : Final2754P.ShortWeak P d B)
  {Msg : Type} [DecidableEq Msg] (u : Spec P) (adv : Adv Salt Msg Answer) (q L : ℕ)
local notation "U" => sample u.game adv q q w
include F

theorem shortRaw [Fintype Msg] (h : q ≤ 380688) :
    (U).law.ev (onTape u.game adv q q w) ≤
      q * Alt131.c + (d+16) * average u.key (q+8)+1/2^344 := by
  let f := fun (i : (U).I) => density u (tracks u adv q i)
  let g := fun (i : (U).I) => leave (Wide.Scan2754P.event P) q 8 ((U).out i).1
    ((U).out i).2.1 ((U).out i).2.2.core.early.length
  have hd0 : 0 ≤ d := by linarith [F.hd, Final2754P.acc_pos P]
  refine (RootGame.mono _ (g:=fun i => q*Alt131.c + d*f i + g i) ?_).trans ?_
  · intro i
    let t := tracks u adv q i
    obtain ⟨l,b,_⟩ := rates u.game t
    refine add_le_add (show 1-(1-price u.game t)^q ≤ q*Alt131.c + d*f i from ?_) (le_refl (g i))
    have z : (q:ℚ)*_root_.Uniform2754.Calls.DigestP.acceptance P ≤ d := by
      have h' : (q:ℚ) ≤ 380688 := by exact_mod_cast h
      exact (mul_le_mul_of_nonneg_right h' (Final2754P.acc_pos P).le).trans F.hd
    have positive := dens_nn u t
    have v : price u.game t ≤ Alt131.c + _root_.Uniform2754.Calls.DigestP.acceptance P * density u t := by
      rw [fresh]
      refine max_le (le_add_of_nonneg_right (mul_nonneg (Final2754P.acc_pos P).le positive)) ?_
      refine le_add_of_nonneg_of_le (by decide +kernel) ?_
      have e : ∑ j, score u t j = _root_.Alias29.U2754.DigestP.odds P u.m * density u t := by
        unfold score density Law.ev atPlace
        rw [mul_sum]
        simp only [mul_assoc]
      exact e.le.trans (mul_le_mul_of_nonneg_right (Draw2754P.odds_hi P _) positive)
    apply (PrefixMean.bounds ((by decide +kernel : 0 ≤ floorQ).trans l) b q).2.1.trans
    apply (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg q)).trans
    rw [mul_add,←mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right z positive)
  rw [RootGame.add,RootGame.add,RootGame.const,RootGame.mul]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (dens_mean u adv q).le hd0)) (leavePay u adv q h)).trans_eq ?_
  rw [show Sm.w.cap = 8 from rfl]
  ring

theorem shortGame [Fintype Msg] (h : q ≤ 380688) :
    Pr[detBad (Wide.Scan2754P.event P) | detGame (config u.game) adv q (2^40)] ≤
      ENNReal.ofReal ((q * Alt131.c + (d+16) * average u.key (q+8)+1/2^344 : ℚ):ℝ) := by
  rw [Sm.capped adv q (2^40) _ (by omega)]
  exact (pay u.game adv q q w).trans
    (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr (shortRaw P F u adv q h)))
#print axioms shortGame
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

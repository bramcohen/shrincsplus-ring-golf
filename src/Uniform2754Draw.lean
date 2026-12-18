import Uniform2754DrawPrice
import Uniform2754DrawReplay
namespace Short2755.Primary.RootGame.Alias29.Draw2754
open Windows RateAudit Finset Counter92 Census Batch Distinct
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped Classical
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable (m : Mask (Fin 512)) (t : Carry)
variable {Msg : Type} [DecidableEq Msg] [Fintype Msg]
    (oth : ProbComp Bool) (adv : Adv Salt Msg Answer) (q l r : ℕ)
local notation "R" => tapeSample (2^26) (pass m t) (dist m t) oth adv q l r

/-- Use the actual new pass law on the left and only the old conditional kernel on the right. -/
theorem collected_transfer (old : _root_.Alias29.Digest.Carry) (g : (c : Place → ℕ) → Body c → ℚ) :
    (R).law.ev (observed m t g oth adv q l r) =
      batch (Load.conditionalDraw m old) g (l+r) (fun _ => 0) default :=
  (all_collected m t g oth adv q l r).trans (same_batch m t old g _ _ _)

theorem pass_scale :
    External.chance (pass m t) (· = true) = ratio * _root_.Alias29.Digest.odds m :=
  (pass_prob m t).trans (odds_scale m)

theorem price_partition (k : Fin 3) (n : ℕ) (H : Bucket n) :
    unitCap k * External.share k H ≤
      ratio * (External.regular k n H + External.header k n H) := by
  rw [cap_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (External.partition k n H) ratio_pos.le

#print axioms collected_transfer
#print axioms pass_scale
#print axioms price_partition
end
end Short2755.Primary.RootGame.Alias29.Draw2754

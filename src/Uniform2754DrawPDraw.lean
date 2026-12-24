import Uniform2754DrawPPrice
import Uniform2754DrawPReplay
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows RateAudit Finset Counter92 Census Batch Distinct
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped Classical
open _root_.Alias29.U2754.DigestP ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable (P : Point) (m : Mask (Fin 512)) (t : Carry P)
variable {Msg : Type} [DecidableEq Msg] [Fintype Msg]
    (oth : ProbComp Bool) (adv : Adv Salt Msg Answer) (q l r : ℕ)
local notation "R" => tapeSample (2^26) (pass P m t) (dist P m t) oth adv q l r

/-- Use the actual new pass law on the left and only the old conditional kernel on the right. -/
theorem collected_transfer (old : _root_.Alias29.Digest.Carry) (g : (c : Place → ℕ) → Body c → ℚ) :
    (R).law.ev (observed P m t g oth adv q l r) =
      batch (Load.conditionalDraw m old) g (l+r) (fun _ => 0) default :=
  (all_collected P m t g oth adv q l r).trans (same_batch P m t old g _ _ _)

theorem pass_scale :
    External.chance (pass P m t) (· = true) = ratio P * _root_.Alias29.Digest.odds m :=
  (pass_prob P m t).trans (odds_scale P m)

theorem price_partition (k : Fin 3) (n : ℕ) (H : Bucket n) :
    unitCap P k * External.share k H ≤
      ratio P * (External.regular k n H + External.header k n H) := by
  rw [cap_scale P,mul_assoc]
  exact mul_le_mul_of_nonneg_left (External.partition k n H) (ratio_pos P).le

#print axioms collected_transfer
#print axioms pass_scale
#print axioms price_partition
end
end Short2755.Primary.RootGame.Alias29.Draw2754P

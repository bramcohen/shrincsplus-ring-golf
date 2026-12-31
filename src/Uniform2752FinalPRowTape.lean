import Uniform2754FinalPReplay
import Uniform2754FinalPLocal
import Uniform2754FinalPSmall
import Uniform2754HeaderPForecast
import Uniform2754HeaderPScale
import Uniform2754DrawPScale
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
theorem header_nn (P : _root_.Alias29.U2754.DigestP.Point) (k : Fin 3) (n : ℕ) (H : Bucket n) :
  0 ≤ header P k n H := by
 unfold header
 exact mul_nonneg (ratio_pos P).le (External.header_nn k n H)
#print axioms header_nn
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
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
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
variable (P : _root_.Alias29.U2754.DigestP.Point)
variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
 (ν : Law K) (u : K → Spec P) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
def headers := view P u adv q w (fun k c H j => Draw2754P.readHeader P (M k) j c H)
theorem headers_ev (j : Place) : (R).tape.ev (headers P u adv q w j) ≤ ν.ev fun k =>
  batch (Draw2754P.conditionalDraw P (M k) (T k)) (Draw2754P.readHeader P (M k) j)
   (2^40+w.cap) (fun _ => 0) default := by
 rw [trial_ev]
 apply RootGame.mono
 intro k
 exact (Draw2754P.all_collected P (u k).m (u k).t (Draw2754P.readHeader P (M k) j) (u k).oth
  (adv k) q (2^40) w.cap).le
def path (i : I) :=
 let t := (sample (G i.1) (adv i.1) q (2^40) w).out i.2
 t.1 ++ t.2.1
theorem point (i : I) :
  (R).tape.mx i ≤ max Alt131.c (sumAt (Draw2754P.liftScore X P) i / 2^127) +
   (sumAt (Draw2754P.liftScore Y P) i + sumAt E i)/2^127 := by
 change price (u i.1).game (path P u adv q w i) ≤ _
 rw [fresh]
 have z := sum_le_sum (s:=univ) (fun j _ => splitAt (u i.1) j (path P u adv q w i))
 rw [←mul_sum,sum_add_distrib,sum_add_distrib] at z
 have py : 0 ≤ sumAt (Draw2754P.liftScore Y P) i :=
  sum_nonneg fun j _ => mul_nonneg (Draw2754P.ratio_pos P).le
   (positive (u i.1) largeLaw.score abovePos j (path P u adv q w i))
 have pe : 0 ≤ sumAt E i :=
  sum_nonneg fun j _ => positive (u i.1) (Draw2754P.header P)
   (fun k n b => Draw2754P.header_nn P k n b) j (path P u adv q w i)
 change 2^127 * (∑ j, score (u i.1) (path P u adv q w i) j) ≤
  sumAt (Draw2754P.liftScore X P) i + sumAt (Draw2754P.liftScore Y P) i + sumAt E i at z
 refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))) ?_
 refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
 rw [←add_div,le_div_iff₀ (by positivity),mul_comm,←add_assoc]
 exact z
#print axioms headers_ev
#print axioms point
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

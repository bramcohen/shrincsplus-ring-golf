import Uniform2754FinalPSetFlags
import Uniform2754FinalWeak
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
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
variable (P : _root_.Alias29.U2754.DigestP.Point) (a : SetData) (u : Input P) (q : ℕ) (w : Row)
open Coverage Credit Shared Grid.Join.CoverageSplit

open Final2754

theorem fresh (xs : List Answer) :
    price (game P a u) xs ≤ Alt131.c + _root_.Uniform2754.Calls.DigestP.acceptance P * density P a xs := by
  have e : chance (dist P a u.t) (event P xs) = density P a xs := by
    obtain ⟨lo,_,eq⟩ := chance_ok (dist P a u.t) (event P xs)
    exact Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
      (Rat.cast_nonneg.mpr lo) (Rat.cast_nonneg.mpr (dens_nn P a xs))).mp
        (eq.trans (cov_now P a u xs)))
  have h0 : 0 ≤ _root_.Uniform2754.Calls.DigestP.acceptance P :=
    (freq_pos P a).le.trans (freq_hi P a)
  change max Alt131.c (chance (pass P a u.t) (· = true)*chance (dist P a u.t) (event P xs)) ≤ _
  rw [pass_prob P a u.t,e]
  exact max_le (le_add_of_nonneg_right (mul_nonneg h0 (dens_nn _ _ _)))
    (le_add_of_nonneg_of_le (by decide +kernel) (mul_le_mul_of_nonneg_right (freq_hi P a) (dens_nn _ _ _)))

def cost := q * (Alt131.c + _root_.Uniform2754.Calls.DigestP.acceptance P * mean a (2^40+w.cap)) +
  earlyCharge a q w
#print axioms fresh
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P

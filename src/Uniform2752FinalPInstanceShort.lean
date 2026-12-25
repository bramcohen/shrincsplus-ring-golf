import Uniform2752FinalPInstanceGame
import Uniform2752FinalPInstance
import Uniform2754FinalPCap
import Uniform2754FinalPPostedCap
import Uniform2754FinalCap
import Uniform2754FinalPostedCap
set_option autoImplicit false
/-! The four old short-path statements at `P0`, recovered from their parametric twins
`Strong2754P.shortRaw`, `shortGame`, `postedShortRaw`, `postedShortGame` with `ShortWeak P0 4 (28650/10000)`. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2752
open Short2755.Primary.RootGame.Alias29.External.Strong2754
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
open Draw2754P.Instance (P0)
local notation "w" => Sm.w
variable {Msg : Type} [DecidableEq Msg] (u : Spec) (adv : Adv Salt Msg Answer) (q : ℕ)
local notation "U" => sample u.game adv q q w

theorem shortRaw_P0 (F : Final2752P.P0Facts) [Fintype Msg] (h : q ≤ 380688) :
    (U).law.ev (onTape u.game adv q q w) ≤
      q * Alt131.c + 20 * average u.key (q+8)+1/2^344 := by
  have h' := Strong2754P.shortRaw P0 (Final2752P.shortWeak_P0 F) (toP u) adv q h
  have e : ((4:ℚ)+16) = 20 := by norm_num
  rw [e] at h'
  first
    | exact h'
    | (rw [toP_game, toP_key] at h'; exact h')
    | simpa only [toP_game, toP_key] using h'

theorem shortGame_P0 (F : Final2752P.P0Facts) [Fintype Msg] (h : q ≤ 380688) :
    Pr[detBad Wide.Scan2754.event | detGame (config u.game) adv q (2^40)] ≤
      ENNReal.ofReal (Final2754.shortBill q u.key:ℝ) := by
  have h' := Strong2754P.shortGame P0 (Final2752P.shortWeak_P0 F) (toP u) adv q h
  have e : ((4:ℚ)+16) = 20 := by norm_num
  rw [e] at h'
  rw [toP_game, toP_key, event_inst] at h'
  simpa only [Final2754.shortBill] using h'

theorem postedShortRaw_P0 (F : Final2752P.P0Facts) [Fintype Msg] (h : q ≤ 380688) :
    (U).law.ev (Stopped.charge u.game adv q q w) ≤
      q * Alt131.c + 20 * average u.key (q+8)+1/2^344 := by
  have h' := Strong2754P.postedShortRaw P0 (Final2752P.shortWeak_P0 F) (toP u) adv q h
  have e : ((4:ℚ)+16) = 20 := by norm_num
  rw [e] at h'
  first
    | exact h'
    | (rw [toP_game, toP_key] at h'; exact h')
    | simpa only [toP_game, toP_key] using h'

theorem postedShortGame_P0 (F : Final2752P.P0Facts) [Fintype Msg] (h : q ≤ 380688) :
    Stopped.posted u.game adv q ≤
      ENNReal.ofReal (Final2754.shortBill q u.key:ℝ) := by
  have h' := Strong2754P.postedShortGame P0 (Final2752P.shortWeak_P0 F) (toP u) adv q h
  have e : ((4:ℚ)+16) = 20 := by norm_num
  rw [e] at h'
  rw [toP_game, toP_key] at h'
  simpa only [Final2754.shortBill] using h'

#print axioms shortGame_P0
#print axioms postedShortGame_P0
end
end Short2755.Primary.RootGame.Alias29.External.Strong2752
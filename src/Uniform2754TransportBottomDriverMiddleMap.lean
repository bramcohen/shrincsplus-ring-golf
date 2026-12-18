import Uniform2754TransportBottomDriverMiddleParts
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
variable {Q L : ℕ} {row : Row} {I : Type} (b : I → Model Q)
  (tag : I → Table → Tape (Q-2) → Prop)
  (p : MiddleBlock (Q-2) L row) (pick : Starts → DigTab → Option (I × Table))
def weighted (f : Test I Q) (u : Option (I × Table)) (t : Tape (Q-2)) : ℝ≥0∞ :=
  match u with
  | none => 0
  | some (i,T) => ENNReal.ofReal (f i T t : ℝ)
def billMap (f : Test I Q) :=
  avg (fair (Q-2)) (fun t => expectedValue (tab (fun (_ : Message) => (config p.game).r0Dist)) fun r =>
    expectedValue (tab (fun _ => p.dist)) fun H => weighted f (pick r H) t)
def Matched : Prop := ∀ r H i T, pick r H = some (i,T) →
  (b i).cfg.Represents T r H p ∧ ∀ t, tag i T t → signal p.game (p.terminal t r H)
theorem matched_le (hm : Matched b tag p pick) :
    billMap p pick (coveredPart b tag) ≤ p.tableBill := by
  apply avg_mono
  intro t
  apply expectedValue_mono
  intro r
  apply expectedValue_mono
  intro H
  change weighted _ (pick r H) t ≤ p.payment t r H
  cases e : pick r H with
  | none => exact bot_le
  | some pair =>
    rcases pair with ⟨i,T⟩
    have h := hm r H i T e
    rw [(b i).cfg.represented t T r H p h.1]
    apply ENNReal.ofReal_le_ofReal
    apply Rat.cast_le.mpr
    apply add_le_add le_rfl
    unfold flag
    split
    · rename_i he
      rw [if_pos (he.imp (h.2 t) id)]
    · split <;> decide
theorem covered_nn (i : I) (T : Table) (t : Tape (Q-2)) : 0 ≤ coveredPart b tag i T t := by
  apply add_nonneg ((b i).cfg.expense_nn t T)
  unfold flag
  split <;> decide
#print axioms matched_le
end
end Uniform2754.Compiler.Tape

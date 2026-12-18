import Alias29ColumnVisible
import Alias29ColumnLift
namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.TableRun
open Projection
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
variable {Msg D : Type} [DecidableEq Msg] [Fintype Msg] [Inhabited D]
    (g : Game D) (d : ProbComp (Option D))
    (A : Adv Salt Msg D) (q L : Nat) (w : Row)
abbrev Disc (Msg D : Type) := Core Salt Msg D
def signal (c : Disc Msg D) :=
  ∃ p ∈ advSeen c, ¬ isHonestSig c p.1 p.2.1 p.2.2 ∧ g.covered c.sd p.2.2
def weightOf (a : Disc Msg D → ℝ≥0∞) (c : Disc Msg D) :=
  if signal g c then (1:ℝ≥0∞) else a { c with otherBad := false }
def observedCore (a : Disc Msg D → ℝ≥0∞) : Aux D Msg := fun _ _ t => a { t.core with otherBad := false }
def onTables (a : Disc Msg D → ℝ≥0∞) :=
  expectedValue (tab (fun (_ : Msg) => (config g).r0Dist)) fun r =>
    expectedValue (tab (fun _ => d)) fun T => weightOf g a (erun (config g) r T A q L emptyCore).1
theorem tables_le (e : 𝒮[accDist (config g)] = 𝒮[d]) (a : Disc Msg D → ℝ≥0∞) (s : ∀ c, a c ≤ 1) :
    onTables g d A q L a ≤ jointValue g A q L w (observedCore a) := by
  unfold onTables
  rw [visibleEV (config g) d e A q L w.cap (weightOf g a) (fun _ _ => rfl)]
  unfold jointValue
  apply expectedValue_mono
  intro b
  apply expectedValue_mono
  intro r
  apply expectedValue_mono
  intro t
  unfold weightOf joint
  by_cases h : signal g t.core
  · rw [if_pos h,if_pos (show detBad g.covered t.core from Or.inr h)]
  rw [if_neg h]
  split
  · exact s _
  · exact le_rfl
#print axioms tables_le
end
end Short2755.Primary.RootGame.Alias29.External.Stopped

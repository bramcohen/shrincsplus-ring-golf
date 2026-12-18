import Alias29ColumnHiddenRun
import Alias29ColumnSignal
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
variable (fee : Disc Msg D → ℕ → ℝ≥0∞)
def chargeAt (z : Disc Msg D × ℕ) :=
  if signal g z.1 then (1:ℝ≥0∞) else fee {z.1 with otherBad := false} z.2
def chargeTables :=
  expectedValue (tab (fun (_ : Msg) => (config g).r0Dist)) fun r =>
    expectedValue (tab (fun _ => d)) fun T => chargeAt g fee (erun (config g) r T A q L emptyCore)
def atCount (s : St Salt Msg D) := fee {s.core with otherBad := false}
def paidAt : Aux D Msg := fun b e =>
  compress (runO (config g) A q L (initSt b e)) (atCount fee)
def CountFixed (b e : List D) := Witness (price g (b++e)) q
  (expectedValue (runO (config g) A q L (initSt b e))
    (fun z => if seenMain g.covered (b++e) z.1 then 1 else atCount fee z.1 z.2))
variable (small : ∀ c n, fee c n ≤ 1)
include small in
theorem chargeTables_le (e : 𝒮[accDist (config g)] = 𝒮[d]) :
    chargeTables g d A q L fee ≤ jointValue g A q L w (paidAt g A q L fee) := by
  unfold chargeTables
  rw [countedEV _ _ e A q L w.cap (chargeAt g fee) (fun _ _ _ => rfl)]
  unfold jointValue
  apply expectedValue_mono
  intro b
  apply expectedValue_mono
  intro a
  unfold joint paidAt
  rw [←count_reduce _ A q L (initSt b a) (atCount fee) (fun _ n => small _ n)
    (fun t => detBad g.covered t.core)]
  apply expectedValue_mono
  intro z
  unfold chargeAt
  by_cases h : signal g z.1.core
  · rw [if_pos h,if_pos (show detBad g.covered z.1.core from Or.inr h)]
  rw [if_neg h]
  split
  · exact small _ _
  · exact le_rfl

def countedComparison (small : ∀ c n, fee c n ≤ 1) (e : 𝒮[accDist (config g)] = 𝒮[d])
    (fixed : ∀ b e : List D, b.length = L → e.length = w.cap → CountFixed g A q L fee b e) :
    Comparison g A q L w (chargeTables g d A q L fee) where
  aux := paidAt g A q L fee
  small b a t := compress_le _ _ (fun _ n => small _ n) t
  cover := chargeTables_le g d A q L w fee small e
  fixed := by
    intro b a hb ha
    unfold Fixed main paidAt
    rw [←count_reduce _ A q L (initSt b a) (atCount fee) (fun _ n => small _ n)
      (seenMain g.covered (b++a))]
    exact fixed b a hb ha
#print axioms countedComparison
end
end Short2755.Primary.RootGame.Alias29.External.Stopped

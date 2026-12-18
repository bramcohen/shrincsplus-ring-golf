import Uniform2754TransportBottomDriverOuterMeterEngine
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
namespace Outer
namespace Joint
namespace Services.Engine
variable (a : Engine) (g : DigGame) (U : Table) (Q L : ℕ) (w : Windows.Row)
def perTape (t : Tape (Q-2)) :=
  (sample g (a.driver U Q t) (Q-2) L w).law.ev (Stopped.charge g (a.driver U Q t) (Q-2) L w)
theorem nonnegative_quote (t : Tape (Q-2)) : 0 ≤ a.perTape g U Q L w t := by
  refine sum_nonneg fun j _ => mul_nonneg ((sample g (a.driver U Q t) (Q-2) L w).law.pos j) ?_
  let v := (sample g (a.driver U Q t) (Q-2) L w).out j
  have h := rates g (v.1++v.2.1)
  exact add_nonneg (bounds h.1 h.2.1 _).1 (leaveNN _ _ _ _ _ _)
theorem reader_bound (safe : a.c.tree.Safe L) (quiet : g.oth = pure false)
    (dd : ProbComp (Option _root_.Alias29.Digest.Answer)) (law : 𝒮[accDist (config g)] = 𝒮[dd])
    (m : Starts → DigTab → ℚ)
    (cap : ∀ r H, a.invoice g U Q L r H (m r H)) :
    (expectedValue (tab (fun (_ : Message) => (config g).r0Dist)) fun r =>
      expectedValue (tab (fun (_ : Salt × Message) => dd)) fun H => ENNReal.ofReal (m r H:ℝ)) ≤
      ENNReal.ofReal ((fair (Q-2)).ev (a.perTape g U Q L w):ℝ) := by
  rw [←avg_nonneg _ _ (a.nonnegative_quote g U Q L w)]
  refine le_trans ?_ (a.posted_total g U Q L safe quiet dd law w)
  unfold Stopped.Reader.tables
  rw [avg_ev]
  apply expectedValue_mono
  intro r
  rw [avg_ev]
  exact expectedValue_mono _ (cap r)
#print axioms reader_bound
end Services.Engine
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

import Uniform2754TransportBottomDriverOuterServiceFinish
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
namespace Services
variable {n : ℕ}
theorem averageCompare (S : Finset Table) (pick : Table → Exchange.Schedule Cell Menu.Answer n)
    (e : Exchange.OpenOn S pick) (f : Table → ℚ) (bill : Table → Tape n → ℚ)
    (cover : ∀ T ∈ S, ∀ d, ∀ V ∈ S,
      (∀ k, (∀ i, (pick T).key d i ≠ some k) → V k = T k) →
      (∀ i k, (pick T).key d i = some k → V k = d i) → f V ≤ bill T d) :
    (∑ T ∈ S, f T) ≤ ∑ T ∈ S, (fair n).ev (bill T) := by
  have h := Exchange.compare S pick e f (fun p => bill p.1 p.2) cover
  have positive : (0:ℚ) < Fintype.card (Tape n) := Nat.cast_pos.mpr Fintype.card_pos
  have a (T : Table) : (∑ _d : Tape n, f T) / (Fintype.card (Tape n):ℚ) = f T := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ positive.ne']
  have b := div_le_div_of_nonneg_right h positive.le
  rw [sum_div,sum_div] at b
  simp only [a] at b
  simp only [fair_ev]
  exact b
#print axioms averageCompare
end Services
namespace Services
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (Q : ℕ)
    (sk : SecretKey) (oracle : Table → Hash)
    (U : Table) (d : Tape (Q-2)) (V : Table)

variable (S : Finset Table) (f : Table → ℚ) (fee : Table → Tape (Q-2) → ℚ)
def feeMean (T : Table) := (fair (Q-2)).ev (fee T)
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

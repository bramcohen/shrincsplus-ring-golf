import Uniform2754TransportBottomDriverOuterServiceMark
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
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

variable (b : Table)
theorem commuteEv {X Y : Type} [Fintype X] (μ : Law X) (S : Finset Y) (f : X → Y → ℚ) :
    μ.ev (fun i => ∑ y ∈ S, f i y) = ∑ y ∈ S, μ.ev (fun i => f i y) := by
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
theorem recover {X : Type} (S : Finset X) (f g : X → ℚ)
    (h : (∑ i ∈ S, f i) / S.card ≤ (∑ i ∈ S, g i) / S.card) :
    (∑ i ∈ S, f i) ≤ ∑ i ∈ S, g i := by
  rcases S.eq_empty_or_nonempty with e | e
  · simp [e]
  exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (card_pos.mpr e) : (0:ℚ) < S.card)).mp h
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

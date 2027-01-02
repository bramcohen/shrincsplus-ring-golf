import Uniform2754TransportBottomDriverOuterMeterQuote
namespace Uniform2754.Compiler.Tape
noncomputable section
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
variable {E I : Type} [Fintype E] [Fintype I]
    (ξ : Law E) (u : E → Supply) (emit : E → Starts → DigTab → I)
def mean (v : I → Table → ℚ) := (inputs ξ u emit).ev fun i => (counting Table).ev (v i)
theorem mean_nn {X : Type} [Fintype X] (μ : Law X) (v : X → ℚ)
    (h : ∀ x, 0 ≤ v x) : 0 ≤ μ.ev v := sum_nonneg fun x _ => mul_nonneg (μ.pos x) (h x)
theorem commute {A B X : Type} [Fintype X] (μ : Law X) (p : ProbComp A) (q : ProbComp B)
    (f : X → A → B → ℝ≥0∞) :
    (expectedValue p fun a => expectedValue q fun b => avg μ fun x => f x a b) =
      avg μ (fun x => expectedValue p fun a => expectedValue q fun b => f x a b) := by
  rw [avg_ev]
  apply congrArg (expectedValue p)
  funext a
  rw [avg_ev]
theorem mean_swap (v : I → Table → ℚ) (h : ∀ i U, 0 ≤ v i U) :
    ENNReal.ofReal (mean ξ u emit v : ℝ) =
      avg ξ (fun e => avg (counting Table) fun U =>
        expectedValue (tab (fun (_ : Message) => (u e).salt)) fun r =>
          expectedValue (tab (fun (_ : Salt × Message) => (u e).answer)) fun H =>
            ENNReal.ofReal (v (emit e r H) U : ℝ)) := by
  rw [mean,←avg_nonneg _ _ (fun i => mean_nn _ _ (h i)),inputs_avg]
  apply congrArg (avg ξ)
  funext e
  rw [←commute]
  simp only [avg_nonneg (counting Table) _ (h _)]
end Services
end Joint
end Outer
end
noncomputable section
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
variable {E I : Type} [Fintype E] [Fintype I]
    (ξ : Law E) (u : E → Supply) (emit : E → Starts → DigTab → I)
    (a : E → Table → Engine) (g : E → DigGame) (Q L : ℕ) (w : Windows.Row)
def line (i : Outer.Coin E Q) := (a i.1.1 i.1.2).perTape (g i.1.1) i.1.2 Q L w i.2
theorem quoteMean :
    ENNReal.ofReal ((Outer.coins ξ Q).ev (line a g Q L w):ℝ) =
      avg ξ (fun e => avg (counting Table) fun U =>
        ENNReal.ofReal ((fair (Q-2)).ev ((a e U).perTape (g e) U Q L w):ℝ)) := by
  let F := fun e U => (fair (Q-2)).ev ((a e U).perTape (g e) U Q L w)
  have h (e U) : 0 ≤ F e U := mean_nn _ _ ((a e U).nonnegative_quote (g e) U Q L w)
  have eq : (Outer.coins ξ Q).ev (line a g Q L w) =
      ξ.ev (fun e => (counting Table).ev (F e)) := by
    unfold Outer.coins
    rw [together_ev,together_ev]
    rfl
  rw [eq,←avg_nonneg _ _ (fun e => mean_nn _ _ (h e))]
  apply congrArg (avg ξ)
  funext e
  exact (avg_nonneg _ _ (h e)).symm

structure Priced (m : I → Table → ℚ) : Prop where
  nn : ∀ i U, 0 ≤ m i U
  safe : ∀ e U, (a e U).c.tree.Safe L
  salt : ∀ e, (u e).salt = (config (g e)).r0Dist
  distribution : ∀ e, 𝒮[accDist (config (g e))] = 𝒮[(u e).answer]
  quiet : ∀ e, (g e).oth = pure false
  caps : ∀ e U r H, (a e U).invoice (g e) U Q L r H (m (emit e r H) U)
theorem line_cost (m : I → Table → ℚ) (p : Priced u emit a g Q L m) :
    mean ξ u emit m ≤ (Outer.coins ξ Q).ev (line a g Q L w) := by
  have hn (j) : 0 ≤ line a g Q L w j :=
    (a j.1.1 j.1.2).nonnegative_quote (g j.1.1) j.1.2 Q L w j.2
  apply Rat.cast_le (K:=ℝ) |>.mp
  apply (ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr (mean_nn _ _ hn))).mp
  rw [mean_swap ξ u emit m p.nn,quoteMean]
  apply avg_mono
  intro e
  apply avg_mono
  intro U
  rw [p.salt e]
  exact (a e U).reader_bound (g e) U Q L w (p.safe e U) (p.quiet e) (u e).answer
    (p.distribution e) (fun r H => m (emit e r H) U) (p.caps e U)
end Services
end Joint
end Outer
end
noncomputable section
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
structure Audit (E I : Type) (Q : ℕ) where
  supply : E → Supply
  emit : E → Starts → DigTab → I
  block : E → Table → Engine
  mask : I → Table → Table → Mask
  reward : I → Table → ℚ
  side : I → Table → ℚ
  main : I → Table → ℚ
  accepted : ∀ i, Witnessed (mask i) (reward i) (side i) (main i) Q
namespace Audit
variable {E I : Type} [Fintype E] [Fintype I] {Q : ℕ} (a : Audit E I Q) (ξ : Law E)
    (g : E → DigGame) (L : ℕ) (w : Windows.Row)
def amount := mean ξ a.supply a.emit a.reward
def fee := mean ξ a.supply a.emit a.side
def rated := Priced a.supply a.emit a.block g Q L a.main
def driver (j : Outer.Coin E Q) := (a.block j.1.1 j.1.2).driver j.1.2 Q j.2
theorem covered (h : a.rated g L) :
    a.amount ξ ≤ (Outer.coins ξ Q).ev (line a.block g Q L w) + a.fee ξ := by
  refine le_trans (b := mean ξ a.supply a.emit a.main + a.fee ξ) ?_ (add_le_add
    (line_cost ξ a.supply a.emit a.block g Q L w a.main h) le_rfl)
  unfold amount fee mean
  rw [←RootGame.add]
  exact RootGame.mono _ (fun i => priced _ _ _ _ _ (a.accepted i))
end Audit
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

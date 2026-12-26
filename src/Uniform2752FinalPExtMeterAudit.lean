import Uniform2752FinalPExtMeterQuote
import Uniform2754TransportBottomDriverOuterMeterAudit

/-!
Statement and proofs; built by the lead before landing.

Statement first. Module M4d of the comparison build plan (A38), lane IA: the extended-policy twins of OuterMeterLines and OuterMeterAudit, over `ExtEngine Mem` (Uniform2752FinalPExtMeterEngine). `lineX`, `quoteMeanX`, `PricedX`
(with `caps` from the extended `invoice`), `line_costX : mean xi u emit m <= (coins xi Q).ev (lineX a g Q L w)`; `AuditX Mem E I Q` (the fields of `Audit`, with `block : E -> Table -> ExtEngine Mem`), `AuditX.amount`, `fee`,
`rated`, `driver`, and `AuditX.covered : a.rated g L -> a.amount xi <= (coins xi Q).ev (lineX a.block g Q L w) + a.fee xi`.
Adapted from OuterMeterLines and OuterMeterAudit (landed); the only change is `Engine` to `ExtEngine Mem` and the renames `line`, `quoteMean`, `Priced`, `line_cost`, `Audit` to their `X` twins (the proofs are those of the landed files,
with `reader_bound` the extended one of ExtMeterQuote). Status of the inputs: as in the landed files (`caps` is the bill hypothesis, status (c)). Joint satisfiability: as in the landed files.
-/
set_option autoImplicit false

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
variable {Mem : Type} {E I : Type} [Fintype E] [Fintype I]
    (ξ : Law E) (u : E → Supply) (emit : E → Starts → DigTab → I)
    (a : E → Table → ExtEngine Mem) (g : E → DigGame) (Q L : ℕ) (w : Windows.Row)
def lineX (i : Outer.Coin E Q) := (a i.1.1 i.1.2).perTape (g i.1.1) i.1.2 Q L w i.2
theorem quoteMeanX :
    ENNReal.ofReal ((Outer.coins ξ Q).ev (lineX a g Q L w):ℝ) =
      avg ξ (fun e => avg (counting Table) fun U =>
        ENNReal.ofReal ((fair (Q-2)).ev ((a e U).perTape (g e) U Q L w):ℝ)) := by
  let F := fun e U => (fair (Q-2)).ev ((a e U).perTape (g e) U Q L w)
  have h (e U) : 0 ≤ F e U := mean_nn _ _ ((a e U).nonnegative_quote (g e) U Q L w)
  have eq : (Outer.coins ξ Q).ev (lineX a g Q L w) =
      ξ.ev (fun e => (counting Table).ev (F e)) := by
    unfold Outer.coins
    rw [together_ev,together_ev]
    rfl
  rw [eq,←avg_nonneg _ _ (fun e => mean_nn _ _ (h e))]
  apply congrArg (avg ξ)
  funext e
  exact (avg_nonneg _ _ (h e)).symm

structure PricedX (m : I → Table → ℚ) : Prop where
  nn : ∀ i U, 0 ≤ m i U
  safe : ∀ e U, (a e U).c.tree.Safe L
  salt : ∀ e, (u e).salt = (config (g e)).r0Dist
  distribution : ∀ e, 𝒮[accDist (config (g e))] = 𝒮[(u e).answer]
  quiet : ∀ e, (g e).oth = pure false
  caps : ∀ e U r H, (a e U).invoiceE (g e) U Q L r H (m (emit e r H) U)
theorem line_costX (m : I → Table → ℚ) (p : PricedX u emit a g Q L m) :
    mean ξ u emit m ≤ (Outer.coins ξ Q).ev (lineX a g Q L w) := by
  have hn (j) : 0 ≤ lineX a g Q L w j :=
    (a j.1.1 j.1.2).nonnegative_quote (g j.1.1) j.1.2 Q L w j.2
  apply Rat.cast_le (K:=ℝ) |>.mp
  apply (ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr (mean_nn _ _ hn))).mp
  rw [mean_swap ξ u emit m p.nn,quoteMeanX]
  apply avg_mono
  intro e
  apply avg_mono
  intro U
  rw [p.salt e]
  exact (a e U).reader_bound (g e) U Q L w (p.safe e U) (p.quiet e) (u e).answer
    (p.distribution e) (fun r H => m (emit e r H) U) (p.caps e U)
#print axioms line_costX
structure AuditX (Mem : Type) (E I : Type) (Q : ℕ) where
  supply : E → Supply
  emit : E → Starts → DigTab → I
  block : E → Table → ExtEngine Mem
  mask : I → Table → Table → Mask
  reward : I → Table → ℚ
  side : I → Table → ℚ
  main : I → Table → ℚ
  accepted : ∀ i, Witnessed (mask i) (reward i) (side i) (main i) Q
namespace AuditX
variable {Mem : Type} {E I : Type} [Fintype E] [Fintype I] {Q : ℕ} (a : AuditX Mem E I Q) (ξ : Law E)
    (g : E → DigGame) (L : ℕ) (w : Windows.Row)
def amount := mean ξ a.supply a.emit a.reward
def fee := mean ξ a.supply a.emit a.side
def rated := PricedX a.supply a.emit a.block g Q L a.main
def driver (j : Outer.Coin E Q) := (a.block j.1.1 j.1.2).driver j.1.2 Q j.2
theorem covered (h : a.rated g L) :
    a.amount ξ ≤ (Outer.coins ξ Q).ev (lineX a.block g Q L w) + a.fee ξ := by
  refine le_trans (b := mean ξ a.supply a.emit a.main + a.fee ξ) ?_ (add_le_add
    (line_costX ξ a.supply a.emit a.block g Q L w a.main h) le_rfl)
  unfold amount fee mean
  rw [←RootGame.add]
  exact RootGame.mono _ (fun i => priced _ _ _ _ _ (a.accepted i))
#print axioms covered
end AuditX
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

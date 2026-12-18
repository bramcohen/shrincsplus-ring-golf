import Uniform2754TransportBottomDriverMiddlePoint
import Uniform2754TransportBottomDriverModel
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
namespace Config
variable (z : Config) {n : ℕ} (d : Tape n) (T : Table) (out : z.Outcome)
    (h : z.actual T z.fuel out)

open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel z.sz (Owner z.m × Coord)) (δ : Dig) (r : Starts) (H : DigTab)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open Short2755 Short2755.Primary
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
variable {L : ℕ} {row : Row} (p : MiddleBlock n L row)
def Represents : Prop :=
  ∃ (y : z.Outcome) (hy : z.actual T z.fuel y) (c : Channel z.sz (Owner z.m × Coord))
    (adv : Adversary z.sz) (cut : z.adv = underCap adv n) (perm : permitted n L),
    (z.cfg T y hy).1 = c.responding frame H (opening (config p.game) r H) ∧
      p = z.block T y hy c p.game row L adv p.dist cut perm p.law p.quiet

theorem represented (ok : z.Represents T r H p) :
    p.payment d r H =
      ENNReal.ofReal ((z.expense d T + flag (signal p.game (p.terminal d r H) ∨
        z.outputs d T = 1) : ℚ):ℝ) := by
  obtain ⟨y,hy,c,ad,cut,perm,s,e⟩ := ok
  refine (congrArg (fun q => MiddleBlock.payment q d r H) e).trans ?_
  refine (z.payment_eq d T y hy c r H p.game row L ad cut perm p.dist p.law p.quiet s).trans ?_
  exact congrArg (fun q : MiddleBlock n L row => ENNReal.ofReal
    ((z.expense d T + flag (signal q.game (q.terminal d r H) ∨ z.outputs d T = 1):ℚ):ℝ)) e.symm
end Config
open Short2755.Primary Short2755.Primary.RootGame
 Short2755
open Windows RateAudit Counter92
variable {Q : ℕ} {I : Type} [Fintype I] (μ : Law I) (b : I → Model Q)
abbrev Test (I : Type) (Q : ℕ) := I → Table → Tape (Q-2) → ℚ
def meanOf (f : Test I Q) :=
  μ.ev fun i => (∑ T ∈ (b i).cfg.good, (fair (Q-2)).ev (f i T)) / (b i).mass
variable (tag : I → Table → Tape (Q-2) → Prop)
def coveredPart : Test I Q := fun i T d =>
  (b i).cfg.expense d T + flag (tag i T d ∨ (b i).cfg.outputs d T = 1)
def otherPart : Test I Q := fun i T d =>
  (b i).rest T d - flag (tag i T d ∨ (b i).cfg.outputs d T = 1)

theorem mean_parts :
    μ.ev (fun i => (b i).charge) =
      meanOf μ b (coveredPart b tag) + meanOf μ b (otherPart b tag) := by
  unfold meanOf
  rw [← RootGame.add]
  apply congrArg μ.ev
  funext i
  unfold Model.charge Config.price
  rw [←add_div,←sum_add_distrib]
  apply congrArg (fun x : ℚ => x / (b i).mass)
  apply sum_congr rfl
  intro T _
  rw [←RootGame.add]
  apply congrArg (fair (Q-2)).ev
  funext d
  unfold coveredPart otherPart
  ring
#print axioms mean_parts
#print axioms Config.represented
end
end Uniform2754.Compiler.Tape

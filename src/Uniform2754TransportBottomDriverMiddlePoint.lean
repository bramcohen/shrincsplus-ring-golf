import Uniform2754TransportBottomDriverMiddleBlock
import Uniform2754TransportBottomDriverUnderReadout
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
variable (game : Game _root_.Alias29.Digest.Answer) (row : Row) (L : ℕ)
    (adv : Adversary z.sz) (cut : z.adv = underCap adv n) (perm : permitted n L)
    (dist : ProbComp (Option _root_.Alias29.Digest.Answer)) (law : 𝒮[accDist (config game)] = 𝒮[dist])
    (quiet : game.oth = pure false)

def block (cut : z.adv = underCap adv n) (perm : permitted n L)
    (law : 𝒮[accDist (config game)] = 𝒮[dist]) (quiet : game.oth = pure false) : MiddleBlock n L row where
  sz := z.sz
  Index := Owner z.m
  SetupType := Layout.Tape
  layout := z.layout
  menu := z.menus T out h
  initial := z.study T out h
  extra := physicalDraw z.layout (z.menus T out h) (z.study T out h) T
  task := compile z.pg z.adv z.tp (z.cfg T out h).2
  channel := c
  game := game
  dist := dist
  law := law
  safe := by rw [cut]; exact under_safe _ _ _ _ _ _ perm
  quiet := quiet

theorem expense_nn : 0 ≤ z.expense d T := by
  unfold expense get
  split
  · apply sum_nonneg
    intro i _
    unfold Action.rent Menu.Transport.Probe.rent
    split
    · exact div_nonneg Menu.exact_limits.1 (sub_pos.mpr Menu.exact_limits.2.1).le
    exact le_rfl
  exact le_rfl

local notation "B" => z.block T out h c game row L adv dist cut perm law quiet (n:=n)
theorem payment_eq (source : (z.cfg T out h).1 = c.responding frame H (opening (config game) r H)) :
    (B).payment d r H =
      ENNReal.ofReal ((z.expense d T +
        flag (signal game ((B).terminal d r H) ∨ z.outputs d T = 1) : ℚ):ℝ) := by
  have outEq := z.under_readout d T out h c (config game) r H emptyCore
    (tinv_empty _ _ _) adv cut L perm source
  let f := (B).terminal d r H
  let R := (B).reward d
  let y := {f with otherBad := false}
  have ho : z.outputs d T = flag (R.hit y) := outEq.1
  have hf : R.fee y = ENNReal.ofReal (z.expense d T : ℝ) := outEq.2
  change (if signal game f ∨ R.hit y then (1:ENNReal) else 0) + R.fee y = _
  have hn (p) : 0 ≤ flag p := by unfold flag; split <;> decide
  rw [Rat.cast_add, ENNReal.ofReal_add (Rat.cast_nonneg.mpr (z.expense_nn d T))
    (Rat.cast_nonneg.mpr (hn _)),add_comm,hf,ho]
  change _ = _ + ENNReal.ofReal (flag (signal game f ∨ flag (R.hit y) = 1) : ℝ)
  by_cases u : R.hit y <;> by_cases v : signal game f <;> simp [flag,u,v]
#print axioms payment_eq
end Config
end
end Uniform2754.Compiler.Tape

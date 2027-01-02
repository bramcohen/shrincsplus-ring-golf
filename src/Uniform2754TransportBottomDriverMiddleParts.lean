import Uniform2754TransportBottomDriverMiddleBlock
import Uniform2754TransportBottomDriverMiddleReadout
import Uniform2754TransportBottomDriverUnderExact
import Uniform2754TransportBottomDriverModel
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
section
namespace Config
variable (z : Config) {n : ℕ} (d : Tape n) (T : Table) (out : z.Outcome)
    (h : z.actual T z.fuel out)

open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel z.sz (Owner z.m × Coord)) (δ : Dig) (r : Starts) (H : DigTab)
theorem under_readout (b : CoreState) (ok : TInv δ r H b) (adv : Adversary z.sz)
    (cut : z.adv = underCap adv n) (L : ℕ)
    (perm : Short2755.Primary.RootGame.Alias29.External.Stopped.permitted n L)
    (source : (z.cfg T out h).1 = c.responding frame H (opening δ r H)) :
    let w := z.layout
    let a := z.menus T out h
    let u := z.study T out h
    let pg := compile z.pg z.adv z.tp (z.cfg T out h).2
    let draw := physicalDraw w a u T
    let f := (wrapped w a u draw (gate w) d c).ending δ r H (original (w.build a u)) pg [] (fun _ => false) n L b
    let R := middleReward w a u draw pg (gate w) d c
    let y := {f with otherBad := false}
    z.outputs d T = flag (R.hit y) ∧
    R.fee y = ENNReal.ofReal (z.expense d T : ℝ) := by
  intro w a u pg draw f R y
  have safe : pg.Safe L := by
    dsimp only [pg]
    rw [cut]
    exact under_safe _ _ _ _ _ _ perm
  have he := middle_eq w a u draw pg (gate w) d c δ r H L safe b ok
  rw [outputs,expense,z.get_eq T out h,z.get_eq T out h]
  dsimp only
  rw [source]
  refine ⟨?_,he.2⟩
  change 1 - survival w a u draw (c.responding frame H (opening δ r H)) pg (gate w) d n = flag (R.hit y)
  rw [he.1]
  unfold survival flag
  simp only [show ∀ i : Fin n, i.val < n from fun i => i.isLt,true_implies]
  split
  · rename_i e
    rw [if_neg (not_exists.mpr e),sub_self]
  · rename_i e
    rw [if_pos (not_not.mp (mt not_exists.mp e)),sub_zero]

#print axioms under_readout
end Config
end

section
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

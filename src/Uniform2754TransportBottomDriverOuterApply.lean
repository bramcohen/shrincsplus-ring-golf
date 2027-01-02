import Uniform2754TransportBottomDriverMiddleParts
import Uniform2754TransportBottomDriverOuterPack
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
namespace Config
variable (z : Config) (Q : ℕ) (sk : SecretKey) (oracle : Table → Hash)
    (T : Table) (out : z.Outcome) (h : z.actual T z.fuel out)
    (d : Tape (Q-2)) (U : Table)

variable (reward : Table → ℚ) (tag : Table → Tape (Q-2) → Prop) (fee : Table → Tape (Q-2) → ℚ)
def residual (T : Table) (d : Tape (Q-2)) :=
  fee T d + flag (tag T d ∨ z.outputs d T = 1)

theorem residual_covers
    (nonneg : ∀ T d, 0 ≤ fee T d)
    (positive : ∀ T out (h : z.actual T z.fuel out) d U, z.Joined Q T out h d U →
      0 < reward U → reward U ≤ 1 ∧ z.Win Q sk oracle U (z.cfg T out h).2)
    (external : ∀ T out (h : z.actual T z.fuel out) d U, z.Joined Q T out h d U →
      0 < reward U → ¬tag T d → z.outputs d T ≠ 1 → reward U > fee T d →
      z.External Q sk oracle T out h d U)
    (finish : ∀ T out (h : z.actual T z.fuel out) d U, z.Joined Q T out h d U →
      0 < reward U → ¬tag T d → z.outputs d T ≠ 1 → reward U > fee T d →
      z.External Q sk oracle T out h d U → z.Returned Q sk oracle T out h d U →
      z.Faithful Q sk oracle T out h d U → False) :
    z.Remaining Q sk oracle reward (z.residual Q tag fee) := by
  intro T out h d U j
  have lo : fee T d ≤ z.residual Q tag fee T d := by
    apply le_add_of_nonneg_right
    unfold flag
    split <;> decide
  refine ⟨(nonneg T d).trans lo,?_⟩
  intro hp
  obtain ⟨hi,win⟩ := positive T out h d U j hp
  refine ⟨hi,win,?_⟩
  intro e
  by_cases hit : tag T d ∨ z.outputs d T = 1
  · rw [residual,flag,if_pos hit]
    exact hi.trans (le_add_of_nonneg_left (nonneg T d))
  obtain ⟨ht,ho⟩ := not_or.mp hit
  by_cases paid : reward U ≤ fee T d
  · exact paid.trans lo
  have gt := lt_of_not_ge paid
  have ex := external T out h d U j hp ht ho gt
  exact False.elim (e.elim (fun bad => bad ex) (fun r => r.elim ho
    (fun y => finish T out h d U j hp ht ho gt ex y.1 y.2)))

theorem residual_exact (T : Table) (d : Tape (Q-2)) :
    z.residual Q tag fee T d - flag (tag T d ∨ z.outputs d T = 1) = fee T d :=
  add_sub_cancel_right _ _
end Config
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
open Channel

abbrev InputAt (E : Type) := E × Starts × DigTab
variable {E : Type} [Fintype E] (ξ : Law E) (x : E → Scene) (Q : ℕ)
def draws : Law (InputAt E) := inputs ξ (fun e => (x e).supply) (fun e r H => (e,r,H))
def publicDriver (z : Coin E Q) := (x z.1.1).driver (Q-2) z.1.2 z.2
def sampled (y : InputAt E) := (x y.1).useAt (Q-2) y.2.1 y.2.2
def detected (y : InputAt E) (T : Table) (t : Tape (Q-2)) := (x y.1).hit (Q-2) T y.2.1 y.2.2 t
structure PhysicalData (x : E → Scene) (Q : ℕ) (y : InputAt E) where
  sk : SecretKey
  oracle : Table → Hash
  reward : Table → ℚ
  fee : Table → Tape (Q-2) → ℚ
  remaining : (sampled x Q y).Remaining Q sk oracle reward
    ((sampled x Q y).residual Q (detected x Q y) fee)
variable (a : ∀ y, PhysicalData x Q y)
def tablesOf (y : InputAt E) : Model Q where
  cfg := sampled x Q y
  sk := (a y).sk
  oracle := (a y).oracle
  reward := (a y).reward
  rest := (sampled x Q y).residual Q (detected x Q y) (a y).fee
  remaining := (a y).remaining
  mass := Fintype.card Table
  covers := card_le_univ _
theorem exact_fee : otherPart (tablesOf x Q a) (detected x Q) = fun y => (a y).fee := by
  funext y T t
  exact (sampled x Q y).residual_exact Q (detected x Q y) (a y).fee T t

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
open Channel

variable {E : Type} [Fintype E] (ξ : Law E) (x : E → Scene) (Q : ℕ)
    (a : ∀ y, PhysicalData x Q y)
def residualMean := meanOf (draws ξ x) (tablesOf x Q a) (fun y => (a y).fee)
theorem groupsOf {L : ℕ} (perm : permitted (Q-2) L) (w : Row)
    (side : ℚ) (paid : residualMean ξ x Q a ≤ side) :
    Nonempty (Strong2754.Split.IndexGroups (coins ξ Q) (fun z => (x z.1.1).game)
      (publicDriver x Q) Q L w (draws ξ x) (tablesOf x Q a) side) := by
  let block := fun j : E × Table => (x j.1).pack (Q-2) j.2 L w perm
  refine ⟨groups ξ (fun e => (x e).supply) (fun e r H => (e,r,H)) (tablesOf x Q a)
    block (detected x Q) _ _ side ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    simp only [tablesOf]
  · intro j
    exact congrArg (fun g => (config g).r0Dist) ((x j.1).game_eq (Q-2) j.2 L w perm)
  · intro j
    exact (x j.1).dist_eq (Q-2) j.2 L w perm
  · intro j t
    exact ((x j.1).game_eq (Q-2) j.2 L w perm).symm
  · intro j t
    exact (x j.1).driver_eq (Q-2) j.2 L w perm t
  · intro e r H T ht
    simp only [tablesOf,sampled,detected,block] at ht ⊢
    constructor
    · apply Scene.covered
      simp only [Config.good,Scene.useAt,Scene.capped,successes,mem_filter,mem_univ,true_and] at ht ⊢
      exact ht
    · exact fun t => ((x e).hit_iff (Q-2) T L w perm r H t).mp
  · rw [exact_fee]
    exact paid

end Outer
end
end Uniform2754.Compiler.Tape

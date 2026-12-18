import Uniform2754TransportBottomDriverMiddleParts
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
#print axioms residual_covers
end Config
end
end Uniform2754.Compiler.Tape

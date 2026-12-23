import Uniform2754TransportBottomDriverOuterServiceReplay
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
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (Q : ℕ)
    (sk : SecretKey) (oracle : Table → Hash)
    (U : Table) (d : Tape (Q-2)) (V : Table)

def Passed : Prop :=
  let H := oracle V
  let result := execute H c.tp (count (after c.pg sk c.adv) 0) 0
  MenuConsistent c ss H V ∧ evalWithAnswerFn H (c.pg .keygen sk) = some c.pk ∧
    3 ≤ calls H (c.pg .keygen sk) ∧ (∀ msg, 1 ≤ calls H (c.pg .sign (sk,msg))) ∧
    (result.1 = true ∧ result.2 ≤ Q)
def Delivered := snapshot c ss U d (Q-2) =
    (.done true,(Raw.eval (oracle V) c.pg sk c.tree).2.2.reverse)
theorem finish (b : Table) (cp : Coupled c ss U d V) (ok : Passed c ss Q sk oracle V)
    (calm : quiet c ss U d b) (ext : OutsideOK c ss U d sk (oracle V)) :
    Delivered c ss Q sk oracle U d V := by
  obtain ⟨consistent,kg,floor,low,passed⟩ := ok
  exact (replay_all c ss U d sk (oracle V) b V cp consistent calm ext _ le_rfl).trans
    (terminal c.pg sk (oracle V) (response c ss U d).plain c.tp c.adv c.pk kg floor low Q passed)
theorem faith (z : Config) (out : z.Outcome) (h : z.actual U z.fuel out)
    (done : z.Returned Q sk oracle U out h d V)
    (hit : z.outputs d U ≠ 1) : z.Faithful Q sk oracle U out h d V := by
  unfold Config.Faithful
  intro w a u cfg t q v mem region target
  have ht : w.FromTable a u U := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  have seen : Event.read q v ∈
      (walk w a u (physicalDraw w a u U) cfg.1 t (gate w) d (Q-2)).1.2 := by
    change (walk w a u (physicalDraw w a u U) cfg.1 t (gate w) d (Q-2)).1 =
      (.done true,(Raw.eval (oracle V) z.pg sk t).2.2.reverse) at done
    rw [done]
    exact mem
  rcases authentic w a u U cfg.1 t d q v ht seen region target with genuine|marked
  · exact genuine
  apply (hit _).elim
  rw [Config.outputs,z.get_eq U out h]
  exact (congrArg (fun x : ℚ => 1 - x) marked).trans (sub_zero _)
def Certified :=
  Delivered c ss Q sk oracle U d V ∧
  ∀ p, let z := row c ss U d p
       ∀ y h, z.Returned Q sk oracle U y h d V ∧ z.Faithful Q sk oracle U y h d V
theorem certify (done : Delivered c ss Q sk oracle U d V)
    (surv : alive c ss U d (Q-2) = 1) :
    Certified c ss Q sk oracle U d V := by
  refine ⟨done,?_⟩
  intro p z y h
  have ret : z.Returned Q sk oracle U y h d V :=
    (recreate c ss U d p y h _ le_rfl).trans done
  refine ⟨ret,faith Q sk oracle U d V z y h ret ?_⟩
  have bound := outputs_paid c ss U d p y h
  rw [surv,sub_self] at bound
  exact ne_of_lt (lt_of_le_of_lt bound zero_lt_one)
#print axioms finish
#print axioms certify
end Services
namespace Services
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (Q : ℕ)
    (sk : SecretKey) (oracle : Table → Hash)
    (U : Table) (d : Tape (Q-2)) (V : Table)

variable (b : Table)
theorem low_input : 0 ≤ loss c ss d b U := by
  unfold loss Adaptive.loss
  split <;> decide
theorem low_both : 0 ≤ combined c ss U d b :=
  add_nonneg (low_input c ss Q U d b) (sub_nonneg.mpr (intervalAt c ss U d (Q-2)).2)
theorem clean (cp : Coupled c ss U d V) (ok : Passed c ss Q sk oracle V)
    (ext : OutsideOK c ss U d sk (oracle V)) (small : combined c ss U d b < 1) :
    Certified c ss Q sk oracle U d V := by
  have calm : quiet c ss U d b := by
    intro e
    unfold combined at small
    rw [e] at small
    exact (not_le.mpr small) (le_add_of_nonneg_right (sub_nonneg.mpr (intervalAt c ss U d (Q-2)).2))
  apply certify c ss Q sk oracle U d V (finish c ss Q sk oracle U d V b cp ok calm ext)
  have e : alive c ss U d (Q-2) = 0 ∨ alive c ss U d (Q-2) = 1 := by
    unfold alive flag
    split <;> simp
  rcases e with e|e
  · unfold combined at small
    rw [e,sub_zero] at small
    exact (not_le.mpr small (le_add_of_nonneg_left (low_input c ss Q U d b))).elim
  exact e
#print axioms clean
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

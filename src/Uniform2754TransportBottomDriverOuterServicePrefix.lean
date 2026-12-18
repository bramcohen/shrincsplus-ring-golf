import Uniform2754TransportBottomDriverOuterServicePrice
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

def panel := assemble c ss d (fun _ => U)
def response := joined c.fallback c.choice (panel c ss U d)
variable (i : Fin n) (z : Menu.Answer) (es : History sz)
theorem earlier (q : Query) (lt : es.length < i.val) :
    (response c ss U (Function.update d i z)).read es q = (response c ss U d).read es q := by
  have ok : es.length < n := lt.trans i.isLt
  have ne : (⟨es.length,ok⟩ : Fin n) ≠ i := by intro e; exact lt.ne (congrArg Fin.val e)
  simp only [response,joined,panel,assemble,entry]
  split
  · simp only [sb,readout,portion,dif_pos ok,Function.update_of_ne ne]
  rfl
theorem issued (m : Message) :
    (response c ss U (Function.update d i z)).sign es m = (response c ss U d).sign es m := by
  simp only [response,joined,panel,assemble,entry]
  cases h : c.choice es m with
  | none => rfl
  | some p =>
    simp only [sb]
    split_ifs <;> rfl
def snapshot (j : ℕ) : Session sz := (answers c ss d U).state j
theorem short (j : ℕ) : (snapshot c ss U d j).2.length ≤ j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    change ((response c ss U d).plain.next (snapshot c ss U d j) ((answers c ss d U).view j)).2.length ≤ j+1
    generalize snapshot c ss U d j = s at *
    rcases s with ⟨pg,h⟩
    change h.length ≤ j at ih
    cases pg <;> simp only [Service.next,List.length_cons] <;> omega
theorem unaffected (j : ℕ) (le : j ≤ i.val) :
    snapshot c ss U (Function.update d i z) j = snapshot c ss U d j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold snapshot
    rw [Run.next,Run.next]
    have e := ih (by omega)
    unfold snapshot at e
    rw [e]
    apply Run.next_eq
    have len := lt_of_le_of_lt (short c ss U d j) (show j < i.val from le)
    change Run.compatible (response c ss U (Function.update d i z)).plain (response c ss U d).plain
      (snapshot c ss U d j) _ _
    generalize snapshot c ss U d j = s at *
    rcases s with ⟨pg,h⟩
    cases pg with
    | done => trivial
    | ask q _ => exact fun _ => earlier c ss U d i z h q len
    | sign m _ => exact issued c ss U d i z h m
#print axioms unaffected
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

import Uniform2752NonceReached
import Uniform2752NonceTrialService

/-! Prior active responses come from the witness trial. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
variable {D : Finset Query} {B : Type} {v : Trial K} {p : P}
open Uniform2752.Reader.Program (queryList)

def KeepEarlier (a : VisitWitness v D B p) : Prop :=
  ∀ i < a.stop, ∀ m, signingAt a.old i m → ∀ z,
    evalWithAnswerFn a.old.h (programs .sign (a.old.sk,m)) = some z →
    a.old.kept (a.old.place m z) → v.kept (v.place m z)

theorem priorActive (a : VisitWitness v D B p)
    (first : ∃ j, a.stop ≤ j ∧ a.old.First j p)
    (kept : KeepEarlier a) {i : ℕ} (lt : i < a.stop)
    (eq : sessionAt a.old i = sessionAt v i) (ag : v.Agree i) : v.Active i := by
  intro m k es rel e
  have here : sessionAt a.old i = (Raw.sign m k,es) :=
    eq.trans (congrArg Prod.fst ((show real programs v.sk v.h v.p v.tree i = _ from ag).trans e))
  have atOld := prefix_agree programs a.old.sk a.old.h a.old.p a.old.tree a.old.x a.agree i lt.le
  have node : Run a.old.p a.old.tree a.old.x i =
      ((Raw.sign m k,es),(Run a.old.p a.old.tree a.old.x i).2) :=
    Prod.ext ((congrArg Prod.fst atOld.symm).trans here) rfl
  obtain ⟨j,le,_,_,_,_,_,prior,_,_⟩ := first
  obtain ⟨z,out,on⟩ := prior i (lt_of_lt_of_le lt le) ⟨m,k,es,_,node⟩ m k es _ node
  have sg : signingAt a.old i m := ⟨k,es,here⟩
  refine ⟨z,?_,kept i lt m sg z out on⟩
  have reads := a.earlier i lt m sg
  have reply := CappedWriter.covered a.old.h v.h (programs .sign (a.old.sk,m))
    (fun q hq => a.hashEq (reads q hq))
  rw [← a.seed,← reply.1]
  exact out

#print axioms priorActive
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce

import Uniform2752NonceTrialStep
import ReaderWriterTrace2752

/-! Count the actual preceding issues and locate the service stars. See NonceRun2752.md. -/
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

def realSign (u : ℕ) : Prop :=
  ∃ m k es rel, real programs w.sk w.h w.p w.tree u = ((Raw.sign m k,es),rel)

def realOrdinal (u : ℕ) :=
  CappedWriter.issues (real programs w.sk w.h w.p w.tree u).1.2

theorem trialApart (u : ℕ) (sign : IsSign w.p w.tree w.x u) :
    ¬ Star w.p w.tree w.x u := by
  obtain ⟨m,k,es,rel,e⟩ := sign
  rintro ⟨es',k',rel',ask⟩
  rw [e] at ask
  cases ask

theorem trialPaid (i : Fin w.N) (sign : realSign w i.val) (agree : w.Agree i.val) :
    Paid (fun j : Fin w.N => Star w.p w.tree w.x j.val)
      (fun j => IsSign w.p w.tree w.x j.val) i := by
  obtain ⟨m,k,es,rel,e⟩ := sign
  have node : IsSign w.p w.tree w.x i.val := by
    unfold CappedWriter.Trial.Agree at agree
    exact ⟨m,k,es,rel,agree.symm.trans e⟩
  obtain ⟨room,block⟩ := CappedWriter.pad_room w.p w.raw w.x 3115008 i.val node
  refine ⟨node,room,?_⟩
  intro j lo hi
  have hit := block (j.val - (i.val-3115008)) (by omega)
  rw [Nat.add_sub_of_le lo] at hit
  exact hit

#print axioms trialApart
#print axioms trialPaid
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce

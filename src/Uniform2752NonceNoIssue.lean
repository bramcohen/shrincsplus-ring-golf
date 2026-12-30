import ReaderFirstIssue2752
import ReaderWriterLaunch2752

/-! The prior history has no issued ticket at the marked place. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
variable {p : P} {j : ℕ}

theorem unkept (first : w.First j p) : ¬ w.kept p := by
  obtain ⟨_,_,_,_,_,_,inactive,m,k,es,rel,z,atJ,out,loc⟩ := first
  intro kept
  apply inactive
  intro n l fs r node
  have same : Raw.sign m k = Raw.sign n l :=
    congrArg (fun s : RunState CappedWriter.size (K × Coord) => s.1.1)
      (atJ.symm.trans node)
  have msg := (Raw.sign.inj same).1
  subst n
  exact ⟨z,out,loc.symm ▸ kept⟩

theorem noPriorIssue (first : w.First j p) {i : ℕ} (le : i ≤ j)
    {m : Message} {v : Option (Signature CappedWriter.size)}
    (event : Event.issue m v ∈ (Run w.p w.tree w.x i).1.2) :
    ∃ sig, v = some sig ∧ w.kept (w.place m sig) ∧ w.place m sig ≠ p := by
  have off := unkept w first
  obtain ⟨_,agree,_,_,_,prior,_,_⟩ := first
  obtain ⟨u,k,es,rel,lt,node,_,out,_⟩ :=
    VerifierRelease.first_issue (pg := programs) (sk := w.sk) (h := w.h)
      (p := w.p) (t := w.tree) (x := w.x) (N := i)
      (fun u hu => agree u (hu.trans le)) event
  obtain ⟨sig,ans,on⟩ := prior u (lt_of_lt_of_le lt le) ⟨m,k,es,rel,node⟩ m k es rel node
  exact ⟨sig,out.symm.trans ans,on,fun loc => off (loc ▸ on)⟩

#print axioms unkept
#print axioms noPriorIssue
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce

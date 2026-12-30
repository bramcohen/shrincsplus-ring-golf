import ReaderPassingQueries2752
import ReaderVerifierRelease2752

/-! The only requested packets are those in this accepted verifier replay.
See ReaderPassingQueries2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.U2752 (size)
open _root_.Alias29.U2752.Verifier.Reference (Decoded candidate)
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2754.DigestP (Point)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab msg chosen)
open Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P (StepsAt PacketsAt event)
open Short2755.Primary.RootGame.Alias29.Event (Ends tables_and_ends)
open Uniform2752.Reader.Program (queryList)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Channel Channel.Live
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
noncomputable section
attribute [local irreducible] msg

variable {h : Hash} {sk : SecretKey} {m : Message} {pk : PublicKey} {pg : Programs size}
    {d : Decoded h m} {es : History size} {need : Query → Prop}
    {P : Point} {xs : List Answer} {y : Answer} {E : Prop}
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.U2752.Verifier.Reference (passing passing_list)

def needs (d : Decoded h m) (pk : PublicKey) (q : Query) : Prop := q ∈ passing h m pk d

theorem machine_of_replay {log : SigningLog size}
    (same : pg .verify (m,pk,d.encode) = machinePrograms images2752 .verify (m,pk,d.encode))
    (ok : candidate h d.digest d.fields pk = some pk)
    (novel : ¬ log.Contains m d.encode)
    (issues : ∀ v, Event.issue m v ∈ es → (⟨m,v⟩ : LogEntry size) ∈ log)
    (answers : ∀ v, (⟨m,v⟩ : LogEntry size) ∈ log → v = evalWithAnswerFn h (pg .sign (sk,m)))
    (transfer : ∀ q, Event.read q (h q) ∈ (Raw.eval h pg sk
      (hashTree (fun _ => Raw.done false) (pg .verify (m,pk,d.encode)))).2.2 → Read h es q) :
    Machine pg sk h m pk d es (needs d pk) log := by
  refine ⟨ok,novel,issues,answers,?_,?_,transfer⟩
  · unfold needs passing
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  · intro q hq
    rw [passing_list pg same ok]
    exact hq

#print axioms machine_of_replay
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease

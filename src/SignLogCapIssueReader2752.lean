import SignLogCapIssueStatement2752
import SignLogReaderLast2752

/-! Equality of the complete reply from the issued parse at the current grant.
See SignLogCapIssue2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.LogStep
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.IssueWire (wire accepts layout Body)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig Starts DigTab opening)
open ReaderService
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

local notation "SzI" => SignerLog.sub.sizes
local notation "PgI" => machinePrograms SignerLog.sub
variable {K : Type} {q : Nat} {sk : SecretKey} {h : Hash} {pk : PublicKey}
  {p : Service SzI (K × Coord)} {x : K × Coord → Label}
  {P : Panel SzI K} {d : Dig} {r : Starts} {H : DigTab} {e : Tape q}
  {es : History SzI} {m : Message} {rel : K × Coord → Bool}

def ReadsIssued (sk : SecretKey) (h : Hash) (pk : PublicKey) (m : Message)
    (reply : Option (Signature SzI)) : Prop :=
  ∀ z, evalWithAnswerFn h (PgI .sign (sk,m)) = some z →
    ∀ b : Body, wire.parse z = some b →
      accepts h m pk b (h (Issued.SplitSalt.ask m (wire.salt z))) →
        reply.bind wire.parse = some b

theorem issuedReply (cert : SignerLog.CapIssue.Statement)
    (key : (evalWithAnswerFn h (SignerLog.sub.run .keygen sk)).output = some pk)
    (ok : ∃ z, evalWithAnswerFn h (PgI .sign (sk,m)) = some z)
    {reply : Option (Signature SzI)} (agree : ReadsIssued sk h pk m reply) :
    reply = evalWithAnswerFn h (PgI .sign (sk,m)) := by
  obtain ⟨z,out⟩ := ok
  obtain ⟨b,parse,valid⟩ := SignerLog.CapIssue.parsed cert key out
  have eq := agree z out b parse valid
  rw [out]
  cases reply with
  | none => contradiction
  | some y =>
    have a := (Issued.SplitSalt.raw_exact layout y b).mp eq
    have c := (Issued.SplitSalt.raw_exact layout z b).mp parse
    exact congrArg some (a.symm.trans c)

theorem Evidence.readsIssued
    (w : Evidence sk h p x P d r H es m rel)
    (hp : (P.schemaAt H (opening d r H)).service (Panel.suffix e) = p) :
    ReadsIssued sk h pk m (p.sign es m (currentView p x es m rel)) := by
  intro z out b parse _
  rw [w.result,w.written.wire w.encoded w.profile] at out
  rw [reply hp w,Option.some.inj out]
  exact parse

theorem issuedLastWriter (cert : SignerLog.CapIssue.Statement)
    (key : (evalWithAnswerFn h (SignerLog.sub.run .keygen sk)).output = some pk)
    (ok : ∀ m, ∃ z, evalWithAnswerFn h (PgI .sign (sk,m)) = some z)
    (t : Raw SzI Bool) (i : Nat)
    (sign : ∃ m k es rel, Run p t x i = ((Raw.sign m k,es),rel))
    (supply : ∀ m k es rel, Run p t x i = ((Raw.sign m k,es),rel) →
      ReadsIssued sk h pk m (p.sign es m (currentView p x es m rel))) :
    ¬ Diff PgI sk h p t x (Run p t x i) := by
  obtain ⟨m,k,es,rel,eq⟩ := sign
  rw [eq]
  exact (sign_step PgI sk h p t x m k es rel).mpr
    (issuedReply cert key (ok m) (supply m k es rel eq))

#print axioms issuedReply
#print axioms Evidence.readsIssued
#print axioms issuedLastWriter
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.LogStep

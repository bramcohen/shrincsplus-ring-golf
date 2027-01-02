import ReaderInstalledEvidence2752
import ReaderInstalledTrace2752

/-! Choose the actual signer at the same inverse-link member as the quarter gate.
ReaderInstalledProducer2752 §10. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial)
open Channel Channel.Live
open Physical (Locator releasedAt isQuarter packed position_inj)
open Uniform2754.Calls.Wire (Position Ring widen)
open _root_.Alias29.U2754.DigestP (Point)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (Ordinary)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images (request)
open _root_.Alias29.Contest (extend)
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open _root_.Alias29.Contest
open _root_.Alias29.U2752.LogCap (tailEntry answer)
open _root_.Alias29.U2752.SignerLog (sub layout_ok size_lt_limit)
open Uniform2752.Loop (baseOf)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab msg opening)
open ReaderService (TicketRow Panel)
open CappedWriter (PanelData size)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.LogCap.BootProof (Returned)
open _root_.Alias29.U2752.SignerLog.Reader.Replay (Witness)
open _root_.Alias29.U2752.Issued.SplitSalt (ask)
open Short2755.Primary.RootGame.Alias29.External (Game config)
open Uniform2752.Digest (pick)
open Uniform2752.Digest.Payment (held)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.U2752.LogCap.BootProof (topAgreement)
open CappedWriter (programs)

structure SignedRow (V : Type) where
  signing : Signing
  input : Menu V
  seed : Loc → BitVec 256
  tree : Raw size Bool

namespace SignedRow
variable {V : Type}

def menu (r : SignedRow V) : Menu V := {r.input with point := point2752}

def atHash (r : SignedRow V) (h : Hash) : Row V where
  menu := r.signing.menu r.menu h
  seed := r.seed
  salt := r.signing.salt
  tree := r.tree

variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (n : ℕ) (back : LocalPool (Rows T a D R) D n → Half → Half → Tables D)

def prepare (u : Member F T a D R) := (rows u).atHash (extend D ∅ (MemberTab.tab u))

abbrev plan := (source (prepare rows)).template sites
abbrev draw := (plan rows sites).expanded n back

theorem trace (trial : (plan rows sites).space n × Half × Half → Trial Empty)
    (point : ∀ y, (trial y).P = point2752) : Traced (draw rows sites n back) trial :=
  tracedExpanded (prepare rows) sites n back trial (fun y _ => point y)

variable (ω : {o // (draw rows sites n back).usable o}) (i j : Half)

abbrev member : Member F T a D R := (((plan rows sites).link n).symm ω).1

theorem salt :
    SaltAt (key i j) (rows (member rows sites n back ω)).signing.salt
      ((draw rows sites n back).gate ω i j) := by
  let P := plan rows sites
  let t := (P.link n).symm ω
  let G := source (prepare rows)
  exact saltFull (G.recordAt t.1) (key i j) (sites (key i j)) t.1.val.2.1.1
    (G.seedAt t.1) (G.saltAt t.1) (swapCells t.2.1 (P.decode i j t.1 t.2.2.1).2).2

theorem signingMatch {w : Trial Empty}
    (grid : OnDraw w (draw rows sites n back) ω i j)
    (saltMem : ∀ m, saltQuery (key i j) m ∈ D)
    (msgMem : ∀ u m, msg u m ∈ D)
    (active : w.kept = (rows (member rows sites n back ω)).menu.active) :
    let u := member rows sites n back ω
    (rows u).signing.Match (rows u).menu (extend D ∅ (MemberTab.tab u)) w
      (draw rows sites n back) ω i j (rows u).seed :=
  ⟨grid,attachedExpanded (prepare rows) sites n back ω i j,
    salt rows sites n back ω i j,saltMem,msgMem,active⟩

#print axioms trace
#print axioms salt
#print axioms signingMatch
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

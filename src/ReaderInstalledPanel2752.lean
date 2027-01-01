import ReaderInstalledSalt2752
import ReaderInstalledActive2752
import ReaderInstalledMessage2752
import ReaderInstalledQuarter2752

/-! One physical panel with computed opening and digest cells. ReaderInstalledProducer2752 §9. -/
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

structure Signing where
  game : Game _root_.Alias29.Digest.Answer
  pair : Node × Node
  rows : TicketRow.Table
  salt : Message → BitVec 256
  shell : Panel size Empty
  accepted : P → Prop
  selector : Option (Message → SaltWire.Salt) := none
  accepted : P → Prop := fun _ => True

namespace Signing
variable (r : Signing) {V : Type} (d : Menu V) (h : Hash)

def digest (d : Menu V) (h : Hash) : DigTab := fun key =>
  let y := h (msg key.1 key.2)
  (pick (mark r.pair) y).bind fun p => if held r.accepted p then some y.toFin else none

theorem digest_eq_of_accepted_eq_active (same : r.accepted = d.active) :
    r.digest d h = fun key =>
      let y := h (msg key.1 key.2)
      (pick (mark r.pair) y).bind fun p => if held d.active p then some y.toFin else none := by
  rw [same]; rfl

def issue (m : Message) : Option (Signature size) :=
  (opening (config r.game) (starts r.salt) (r.digest d h) m).bind
    (fun q => (r.rows q).bind (fun row => row.pack q))

def ticket (f : Message → SaltWire.Salt) (m : Message) : Option (Signature size) :=
  let q : TicketRow.Key := (f m,(h (msg (f m) m)).toFin)
  (r.rows q).bind fun row => row.pack q

def reply (m : Message) := match r.selector with
  | none => r.issue d h m
  | some f => r.ticket h f m

def menu : Menu V := {d with payload := fun _ m => r.reply d h m}

variable {Ω : Type} {N : ℕ} {D : Finset Query} {B : Draw Ω Empty V N D}
    {ω : {o // B.usable o}} {i j : Half} {w : Trial Empty} {S : Loc → BitVec 256}

structure Match (w : Trial Empty) (B : Draw Ω Empty V N D)
    (ω : {o // B.usable o}) (i j : Half) (S : Loc → BitVec 256) : Prop where
  grid : OnDraw w B ω i j
  row : Attached (r.menu d h) S h (key i j) (B.gate ω i j)
  saltAt : SaltAt (key i j) r.salt (B.gate ω i j)
  saltMem : ∀ m, saltQuery (key i j) m ∈ D
  msgMem : ∀ u m, msg u m ∈ D
  active : w.kept = d.active

variable {r d h} (x : r.Match d h w B ω i j S)

include x in
theorem Match.start (m : Message) :
    starts r.salt m = baseOf (tailEntry w.sk m) w.h := by
  rw [x.grid.seed]
  exact starts_eq r.salt x.saltAt x.row.key_eq (drawKeeps x.grid) x.saltMem m

def Match.panel (off : r.selector = none) : PanelData w where
  d := config r.game
  r := starts r.salt
  H := r.digest d h
  panel := TicketRow.panel r.rows r.shell
  room := by change 2^25 ≤ (2^26 : ℕ); decide
  line m i := congrArg (fun u : SaltWire.Salt => u + (i : SaltWire.Salt)) (x.start m)
  sign := by
    intro es m v
    rw [x.grid.service,gridServiceP,← B.hd ω i j,x.row.layer]
    change r.reply d h m = _
    rw [reply,off] <;> rfl

theorem Match.cells (off : r.selector = none) (m : Message) (u : ℕ) (bound : u < 2^25) :
    (x.panel off).H ((x.panel off).d.line ((x.panel off).r m) u,m) =
      (pick (mark r.pair) (answer (tailEntry w.sk m) w.h u)).bind fun p =>
        if held r.accepted p then some (answer (tailEntry w.sk m) w.h u).toFin else none := by
  let v := (x.panel off).d.line ((x.panel off).r m) u
  have eq : h (msg v m) = answer (tailEntry w.sk m) w.h u := by
    have same := message_eq x.row (drawKeeps x.grid) _ (x.msgMem v m) (msg_low m v)
    exact same.symm.trans (congrArg (fun q : Query => w.h q) ((x.panel off).frame m u bound))
  change (pick (mark r.pair) (h (msg v m))).bind (fun p =>
    if held r.accepted p then some (h (msg v m)).toFin else none) = _
  rw [eq]

/-- Only the legacy InstalledAt path needs equality with the activity cells.
A retained inactive ticket can make this fail. The issued writer uses Match.cells directly. -/
def LegacyCells (w : Trial Empty) (m : Message) : Prop :=
  ∀ u < 2^25,
    let y := answer (tailEntry w.sk m) w.h u
    (pick (mark r.pair) y).bind (fun p => if held r.accepted p then some y.toFin else none) =
    (pick (mark r.pair) y).bind (fun p => if held w.kept p then some y.toFin else none)

theorem Match.install (off : r.selector = none) (hacc : r.accepted = d.active)
    (m : Message) {tree}
    (height : w.P.h = 197) (token : w.P.T = 75723)
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some r.pair)
    (boot : Returned w.sk m w.h r.pair tree)
    (live : ∀ p, w.kept p → ∃ t, Witness w.sk m (mark r.pair) w.h p t)
    (legacy : r.LegacyCells w m) :
    w.InstalledAt (x.panel off) m r.pair tree :=
  ⟨height,token,top,boot,live,fun u hu => (x.cells off m u hu).trans (legacy u hu)⟩

#print axioms Match.start
#print axioms Match.panel
#print axioms Match.cells
#print axioms Match.install
end Signing
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

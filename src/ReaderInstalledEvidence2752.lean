import ReaderInstalledPanel2752
import Uniform2752FinalPPoint2752
import SignLogA5Actual2752

/-! Return the physical boot tree from the installed top equality. ReaderInstalledProducer2752 §10. -/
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

namespace Signing
def Evidence (r : Signing) (w : Trial Empty) (m : Message) : Prop :=
  (∀ p, w.kept p → ∃ t, Witness w.sk m (mark r.pair) w.h p t) ∧
    OutputRows w r.rows m

def AtNode (r : Signing) (w : Trial Empty) (u : ℕ) : Prop :=
  ∀ m k es rel, Run w.p w.tree w.x u = ((Raw.sign m k,es),rel) → r.Evidence w m

variable {V Ω : Type} {N : ℕ} {D : Finset Query} {B : Draw Ω Empty V N D}
    {ω : {o // B.usable o}} {i j : Half} {w : Trial Empty} {S : Loc → BitVec 256}
    {r : Signing} {d : Menu V} {h : Hash}
    (x : r.Match d h w B ω i j S) (point : w.P = point2752)
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some r.pair)
include x point top

theorem Match.activeRows {u : ℕ} (data : r.AtNode w u) :
    ActiveRows w x.panel r.rows u := by
  intro m k es rel node
  obtain ⟨live,visits⟩ := data m k es rel node
  obtain ⟨tree,boot⟩ := (topAgreement w.sk m w.h r.pair top).returned
  have ht : w.P.h = 197 := by rw [point] <;> rfl
  have tok : w.P.T = 75723 := by rw [point] <;> rfl
  exact ⟨⟨r.pair,tree,x.install m ht tok top boot live⟩,visits⟩

theorem Match.prior {u : ℕ} (data : r.AtNode w u)
    (ag : w.Agree u) (active : w.Active u) (sign : IsSign w.p w.tree w.x u) :
    w.Agree (u+1) :=
  priorOfRows w x.panel r.rows r.shell rfl ag active (x.activeRows point top data) sign

theorem Match.split
    (data : ∀ u < w.N, w.Clear → w.Agree u → w.Active u →
      IsSign w.p w.tree w.x u → r.AtNode w u) :
    SignSplitKG programs w.sk w.h w.p w.tree w.x (fun _ => 1) w.Keep w.E
      (ILaunch programs w.sk w.h w.p w.tree w.x w.N w.E w.Active w.Fits) False w.N :=
  splitOfRows w x.panel r.rows r.shell rfl fun u hu clear ag active sign =>
    x.activeRows point top (data u hu clear ag active sign)

#print axioms Match.activeRows
#print axioms Match.prior
#print axioms Match.split
end Signing
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

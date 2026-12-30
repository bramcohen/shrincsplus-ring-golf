import ReaderWriterReplay2752
import ReaderWriterLaunch2752
import ReaderWriterReceipt2752
import ReaderVerifierRelease2752
import SignLogReaderStep2752

/-! Compare the physical output with the service at the newly merged view.
See R9aWriter2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open _root_.Alias29.Contest
open _root_.Alias29.U2752.SignerLog (sub layout_ok size_lt_limit)
open _root_.Alias29.U2752.Issued.SplitSalt (ask)
open Uniform2752.Loop (Loaded nonce nonce_index baseOf)
open Short2755.Primary.RootGame.Alias29.External (Game config)
open _root_.Alias29.U2752.LogCap (tailEntry Ready)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Reader (Plan)
open _root_.Alias29.U2752.Signer.Scan.PathWire.Selected (Offer Tail)
open _root_.Alias29.U2752.Signer.Scan.PathWire (observed)
open _root_.Alias29.U2752.Wire (Sig2752 pack)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.Phys (selectPhys_some)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig Starts DigTab opening)
open ReaderService (Panel record)
open LogStep (currentView sign_step)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000
noncomputable section

structure PanelData {K : Type} (w : Trial K) where
  d : Dig
  r : Starts
  H : DigTab
  panel : Panel size K
  room : 2^25 ≤ d.T
  line : ∀ m (i : ℕ), d.line (r m) i = baseOf (tailEntry w.sk m) w.h + (i : SaltWire.Salt)
  sign : ∀ es m v, w.p.sign es m v =
    panel.payload (es.map (record (opening d r H))) m v (opening d r H m)

namespace PanelData
variable {K : Type} {w : Trial K}

def installed (g : Game _root_.Alias29.Digest.Answer) (r : Starts) (H : DigTab)
    (panel : Panel size K) {n : ℕ} (tape : Tp n)
    (starts : ∀ m, r m = baseOf (tailEntry w.sk m) w.h)
    (service : (panel.schemaAt H (opening (config g) r H)).service tape = w.p) :
    PanelData w where
  d := config g
  r := r
  H := H
  panel := panel
  room := by change 2^25 ≤ (2^26 : ℕ); decide
  line := fun m i => congrArg (fun a : SaltWire.Salt => a + (i : SaltWire.Salt)) (starts m)
  sign := by
    intro es m v
    exact congrArg (fun p : Service size (K × Coord) => p.sign es m v) service.symm

theorem frame (b : PanelData w) (m : Message) (i : ℕ) (hi : i < 2^25) :
    ask m (b.d.line (b.r m) i) = SaltWire.index (tailEntry w.sk m) w.h i := by
  have loaded : Loaded (tailEntry w.sk m) m :=
    (_root_.Alias29.Images.StartupGuard.initial_inputs sub w.sk m rfl rfl
      layout_ok size_lt_limit).message
  let n := 2^25 - 1 - i
  have hn : n < 2^25 := by unfold n; omega
  have q := nonce_index loaded (by decide : 2^25 ≤ 2^64) w.h n hn
  rw [nonce,show 2^25 - 1 - n = i by unfold n; omega,
    show 2^25 - (n+1) = i by unfold n; omega] at q
  rw [b.line]
  exact q

#print axioms frame
end PanelData

namespace Trial
variable {K : Type} (w : Trial K) (b : PanelData w)
    (es : History size) (m : Message) (rel : K × Coord → Bool)

def readPlace (a : Plan) (i : ℕ) :=
  (Short2755.Primary.RootGame.Alias29.Draw2754P.read w.P (a.word i).toFin).1

def Offered (a : Plan) (i : ℕ) (p : Place) : Prop :=
  ∃ s y k r (f : Offer s y k r w.h (b.d.line (b.r m) i)),
    Arrived (tailEntry w.sk m) w.h y ∧
    (a.retained p = true →
      ∀ path, Tail k r (observed k r s) y path →
        ∃ v : Sig2752 k, b.panel.payload (es.map (record (opening b.d b.r b.H))) m
          (currentView w.p w.x es m rel) (some (b.d.line (b.r m) i,a.scan.answer i)) =
          some (pack v) ∧ VerifierRelease.Fields v (f.ok.head.attach path))

def Prepared : Prop :=
  ∀ T tree mark s, Arrived (tailEntry w.sk m) w.h T → _root_.Alias29.U2752.Issued.Halt im T →
    Arrived (tailEntry w.sk m) w.h s → Ready (tailEntry w.sk m) tree w.h mark 0 0 s →
    ∃ a : Plan, a.mark = mark ∧
      (∀ i, a.word i = w.h (SaltWire.index (tailEntry w.sk m) w.h i)) ∧
      (∀ i < 2^25, b.H (b.d.line (b.r m) i,m) = a.scan.cell i) ∧
      (∀ i < 2^25, ∀ p, Uniform2752.Digest.pick a.mark (a.word i) = some p →
        w.kept (w.readPlace a i) → a.retained p = true) ∧
      Payments (tailEntry w.sk m) tree T w.h a (w.Offered b es m rel a)

theorem reply (boot : _root_.Alias29.U2752.SignFloor.BootGoal)
    (prep : w.Prepared b es m rel) {z : Signature size}
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z)
    (kept : w.kept (w.place m z)) :
    w.p.sign es m (currentView w.p w.x es m rel) = some z := by
  obtain ⟨T,tree,mark,s,run,halt,buf,arr,ready⟩ := from_result boot out
  obtain ⟨a,rfl,words,cells,live,payments⟩ := prep T tree mark s run halt arr ready
  obtain ⟨i,j,fs,p,act,past,sel,s₀,y,k,r,f,atY,fields⟩ :=
    from_start run halt words payments arr ready
  have hi : i < 2^25 := by have := act.2; omega
  obtain ⟨path,tail,_,packed,salt⟩ := from_offer run halt atY f
  rw [buf] at salt packed
  have on : a.retained p = true := by
    apply live i hi p (selectPhys_some sel).1
    unfold place at kept
    rw [salt,b.frame m i hi,← words i] at kept
    exact kept
  have win := past.winner sel on b.d b.r b.H m (hi.trans_le b.room)
    (fun j hj => cells j (hj.trans_lt hi))
  obtain ⟨v,payload,equal⟩ := fields on path tail
  rw [b.sign,win.lookup,payload,VerifierRelease.same_bytes equal,← packed]

def Inputs : Prop :=
  ∀ i < w.N, w.Clear → w.Agree i →
    ∀ m k es rel, Run w.p w.tree w.x i = ((Raw.sign m k,es),rel) → w.Prepared b es m rel

theorem lastWriter (boot : _root_.Alias29.U2752.SignFloor.BootGoal) (inputs : w.Inputs b)
    (keep : w.Keep) (gen : ¬ IGen w.sk w.p w.tree w.x w.N)
    (off : ¬ ∃ j < w.N, w.E j) (i : ℕ) (hi : i < w.N) (agree : w.Agree i)
    (sign : IsSign w.p w.tree w.x i) (active : w.Active i) :
    ¬ Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x i) := by
  obtain ⟨m,k,es,rel,atI⟩ := sign
  obtain ⟨z,out,on⟩ := active m k es rel atI
  have prep := inputs i hi ⟨keep,gen,off⟩ agree m k es rel atI
  rw [atI]
  apply (sign_step programs w.sk w.h w.p w.tree w.x m k es rel).mpr
  exact (w.reply b es m rel boot prep out on).trans out.symm

theorem split (boot : _root_.Alias29.U2752.SignFloor.BootGoal) (inputs : w.Inputs b) :
    SignSplitKG programs w.sk w.h w.p w.tree w.x (fun _ => 1) w.Keep w.E
      (ILaunch programs w.sk w.h w.p w.tree w.x w.N w.E w.Active w.Fits) False w.N :=
  signSplitKG_launch programs w.sk w.h w.p w.tree w.x w.N w.Keep w.E w.Active w.Fits
    (w.lastWriter b boot inputs) w.fits

#print axioms reply
#print axioms lastWriter
#print axioms split
end Trial
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter

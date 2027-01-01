import R9aPaymentPanel2752

/-! The banked scan yields the same selected opening used by the writer.
See docs/reduction/R9aPaymentSearch2752.md. -/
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

namespace Trial
variable {K : Type} (w : Trial K) (b : PanelData w)
    (es : History size) (m : Message) (rel : K × Coord → Bool)

theorem replyB (boot : _root_.Alias29.U2752.SignFloor.BootGoal)
    (prep : w.PreparedB b es m rel) {z : Signature size}
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z)
    (kept : w.kept (w.place m z)) :
    w.p.sign es m (currentView w.p w.x es m rel) = some z := by
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result boot out
  obtain ⟨tree,s,a,arr,ready,words,cells,live,payments⟩ := prep T run halt
  obtain ⟨i,j,fs,p,act,past,sel,s₀,y,k,r,f,atY,fields⟩ :=
    from_banked run halt words payments arr ⟨[],ready⟩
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

def InputsB : Prop :=
  ∀ i < w.N, w.Clear → w.Agree i →
    ∀ m k es rel, Run w.p w.tree w.x i = ((Raw.sign m k,es),rel) → w.PreparedB b es m rel

/-- The two remaining services are installation at the signed message and
field agreement for the physically selected offer of that installation. -/
theorem inputsOfFields
    (installed : ∀ i < w.N, w.Clear → w.Agree i →
      ∀ m k es rel, Run w.p w.tree w.x i = ((Raw.sign m k,es),rel) →
        ∃ pair tree, w.InstalledAt b m pair tree)
    (fields : ∀ i < w.N, w.Clear → w.Agree i →
      ∀ m k es rel, Run w.p w.tree w.x i = ((Raw.sign m k,es),rel) →
        ∀ pair tree (d : w.InstalledAt b m pair tree), w.FieldsAtReturn b es m rel d.plan) :
    w.InputsB b := by
  intro i hi clear agree m k es rel atI
  obtain ⟨pair,tree,d⟩ := installed i hi clear agree m k es rel atI
  exact w.preparedB b es m rel d (fields i hi clear agree m k es rel atI pair tree d)

theorem lastWriterB (boot : _root_.Alias29.U2752.SignFloor.BootGoal) (inputs : w.InputsB b)
    (keep : w.Keep) (gen : ¬ IGen w.sk w.p w.tree w.x w.N)
    (off : ¬ ∃ j < w.N, w.E j) (i : ℕ) (hi : i < w.N) (agree : w.Agree i)
    (sign : IsSign w.p w.tree w.x i) (active : w.Active i) :
    ¬ Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x i) := by
  obtain ⟨m,k,es,rel,atI⟩ := sign
  obtain ⟨z,out,on⟩ := active m k es rel atI
  have prep := inputs i hi ⟨keep,gen,off⟩ agree m k es rel atI
  rw [atI]
  apply (sign_step programs w.sk w.h w.p w.tree w.x m k es rel).mpr
  exact (w.replyB b es m rel boot prep out on).trans out.symm

theorem splitB (boot : _root_.Alias29.U2752.SignFloor.BootGoal) (inputs : w.InputsB b) :
    SignSplitKG programs w.sk w.h w.p w.tree w.x (fun _ => 1) w.Keep w.E
      (ILaunch programs w.sk w.h w.p w.tree w.x w.N w.E w.Active w.Fits) False w.N :=
  signSplitKG_launch programs w.sk w.h w.p w.tree w.x w.N w.Keep w.E w.Active w.Fits
    (w.lastWriterB b boot inputs) w.fits

#print axioms replyB
#print axioms inputsOfFields
#print axioms lastWriterB
#print axioms splitB
end Trial
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter

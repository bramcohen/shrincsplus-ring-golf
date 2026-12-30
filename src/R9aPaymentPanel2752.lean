import R9aPaymentSplit2752
import R9aPaymentBoot2752
import R9aPaymentPlace2752
import R9aTraversal2752
import ReaderWriterActive2752

/-! The field service consumes exactly the retained offer of the paid run.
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

open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.LogCap (saltAt answer)
open _root_.Alias29.U2752.LogCap.BootProof (Returned)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid ScanB ReturnedOffer paidSplit)
open _root_.Alias29.U2752.SignerLog.Reader.Replay
  (Witness planOfRetained planOfRetained_failed)
open _root_.Alias29.U2752.Signer.Scan.PathWire (profile)
open Uniform2752.Digest (pick)
open Uniform2752.Digest.Payment (held kept_of_pick)

namespace Trial
variable {K : Type} (w : Trial K) (b : PanelData w)
    (es : History size) (m : Message) (rel : K × Coord → Bool)

/-- Facts about the installation, independent of any caller return. -/
structure InstalledAt (pair : Node × Node) (tree : MachineState) : Prop where
  height : w.P.h = 197
  token : w.P.T = 75723
  top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair
  boot : Returned w.sk m w.h pair tree
  live : ∀ p, w.kept p → ∃ t, Witness w.sk m (mark pair) w.h p t
  cells : ∀ i < 2^25, b.H (b.d.line (b.r m) i,m) =
    (pick (mark pair) (answer (tailEntry w.sk m) w.h i)).bind fun p =>
      if held w.kept p then some (answer (tailEntry w.sk m) w.h i).toFin else none

variable {w b m} {pair : Node × Node} {tree : MachineState}

def InstalledAt.plan (d : w.InstalledAt b m pair tree) : Plan :=
  planOfRetained d.top d.boot
    (retained := held w.kept) (fun p hp => d.live p (of_decide_eq_true hp))
    (answer (tailEntry w.sk m) w.h) (saltAt (tailEntry w.sk m) w.h)

theorem InstalledAt.kept (d : w.InstalledAt b m pair tree)
    (i : ℕ) (p : Place) (hit : pick d.plan.mark (d.plan.word i) = some p)
    (keep : w.kept (w.readPlace d.plan i)) : d.plan.retained p = true :=
  kept_of_pick d.height d.token hit (kept := w.kept) keep

theorem panelSalt (b : PanelData w) (m : Message) (i : ℕ) (hi : i < 2^25) :
    saltAt (tailEntry w.sk m) w.h i = b.d.line (b.r m) i := by
  rw [b.line]
  change baseOf (tailEntry w.sk m) w.h + ((2^25 - 1 - (2^25 - 1 - i) : ℕ) : SaltWire.Salt) = _
  rw [show 2^25 - 1 - (2^25 - 1 - i) = i by omega]

variable (w b m)

/-- Only the field comparison at an already selected physical callback.
The service receives the full records, including the offer input. -/
def FieldsAtReturn (a : Plan) : Prop :=
  ∀ (x : Paid), x.sk = w.sk → x.m = m → x.h = w.h →
    x.a = a.word x.i → x.r = b.d.line (b.r m) x.i →
    ∀ s t, ReturnedOffer x s t → Arrived (tailEntry w.sk m) w.h t →
    ∀ f : Offer s t (profile x.p) x.rowIndex w.h (b.d.line (b.r m) x.i),
    a.retained x.p = true → ∀ path, Tail (profile x.p) x.rowIndex
      (observed (profile x.p) x.rowIndex s) t path →
      ∃ v : Sig2752 (profile x.p),
        b.panel.payload (es.map (record (opening b.d b.r b.H))) m
          (currentView w.p w.x es m rel) (some (b.d.line (b.r m) x.i,a.scan.answer x.i)) =
          some (pack v) ∧ VerifierRelease.Fields v (f.ok.head.attach path)

/-- Banked version of Prepared. Keep the concrete first scan and its arrival. -/
def PreparedB : Prop :=
  ∀ T, Arrived (tailEntry w.sk m) w.h T →
    _root_.Alias29.U2752.Issued.Halt im T →
    ∃ tree s (a : Plan), Arrived (tailEntry w.sk m) w.h s ∧
      ScanB (tailEntry w.sk m) tree w.h a.mark [] 0 0 s ∧
      (∀ i, a.word i = w.h (SaltWire.index (tailEntry w.sk m) w.h i)) ∧
      (∀ i < 2^25, b.H (b.d.line (b.r m) i,m) = a.scan.cell i) ∧
      (∀ i < 2^25, ∀ p, pick a.mark (a.word i) = some p →
        w.kept (w.readPlace a i) → a.retained p = true) ∧
      PaymentsB (tailEntry w.sk m) tree T w.h a (w.Offered b es m rel a)

theorem preparedB (d : w.InstalledAt b m pair tree)
    (service : w.FieldsAtReturn b es m rel d.plan) : w.PreparedB b es m rel := by
  intro T _ _
  obtain ⟨arr,scan,start,front⟩ := d.boot.arrivedBank d.top
  refine ⟨tree,_,d.plan,arr,scan,fun _ => rfl,d.cells,fun i _ p => d.kept i p,?_⟩
  intro i j fs old past atScan p sel u pay n c steps _ _
  let x : Paid := ⟨w.sk,m,w.h,pair,tree,fs,i,j,old,u,p,d.top,d.boot,front,start,atScan.1,sel,pay⟩
  rcases paidSplit x atScan.2 with ⟨r,t,failed,bad⟩|⟨s,t,out⟩
  · obtain ⟨toT,back,zero,bank,_⟩ := failed
    refine .inl ⟨t,r,toT,back,zero,bank,?_⟩
    exact ⟨p,(selectPhys_some sel).1,bad⟩
  · have hi : i < 2^25 := by have := atScan.1.live.2; omega
    have salt : x.r = b.d.line (b.r m) x.i := panelSalt b m i hi
    have here := (past.scan atScan.1 steps).trans out.arrived
    have f := out.offer
    rw [salt] at f
    exact .inr ⟨s,t,profile x.p,x.rowIndex,f,here,
      service x rfl rfl rfl rfl salt s t out here f⟩

#print axioms InstalledAt.plan
#print axioms InstalledAt.kept
#print axioms panelSalt
#print axioms preparedB
end Trial
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter

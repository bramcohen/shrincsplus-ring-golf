import SignLogRetainedTopColumns2752
import ReaderMenuStart2752

/-! See SignLogRetainedAtHit2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Attached.Route (height)
open Attached.Route.HeadTrail (labels)
open Verifier.Reference.Selected (Joined)
open Uniform2752.CountScreen hiding row
open Reload
open TopSeek (side)
variable {x : Paid} {d w z a b s t i u v l r e g : MachineState} {y : ℕ}
  {h : Height} {A c : ℕ → ℕ} {L : Finset (Cache.Slot h)} {q p : Word} {xs ys : List Word}

theorem OwnerView.writeTable (view : OwnerView x A c L s) (eq : h = height x.p)
    (paid : PaidKept x) (launch : Launch x d w)
    {R : Retained x d w z s i} (head : KeptHead R) :
    ∃ C : WriteTable R, C.head = head := by
  obtain ⟨U,M,rows,start⟩ := view.rowsStart eq R
  obtain ⟨first,last,run⟩ := launch.topRun
  obtain ⟨Y,low,top⟩ := head.tables (TopChain.ends x.topLeaf)
  have tr : TopTriple first x.p.2.2.2.val
      (Verifier.Reference.Selected.tipPacket R.a R.wire 3 (Y 3)) := by
    rw [top]
    exact run.triple R
  refine ⟨⟨U,M,Y,head,rows,start,view.compared eq R,run.compared R,view.ring eq R,
    ?_,low,run.firstWrite (Y := Y) head tr,fun _ hm => run.later head hm⟩,rfl⟩
  intro digit read
  rw [top]
  exact run.columns paid head read

def JoinedHit (x : Paid) (d w z s i : MachineState) : Prop :=
  ∃ R : Retained x d w z s i, ∃ C : WriteTable R, ∃ D : (l : Fin 4) → Draw.Entry l.val,
    Joined x.h R.a R.wire (CapIssue.packetKey x.h x.roots) R.o R.pair
      D (R.nodes 0 0) (R.endpoint R.nodes 0) (R.tipAt C.Y) (fun l => R.endpoint R.nodes l.succ)
      (labels R.pr) (x.across.setWidth 128)

theorem Origins.joinedHit (origins : Origins x h A c L l) (live : Evidence A c L l r ys)
    (paid : PaidKept x) (front : Front x d w y g z a b) (launch : Launch x d w)
    (ready : nextReady x d w .ht0 y g) (eq : h = height x.p)
    (path : Reach x h c q l r ys s t (p::xs)) (st : BucketState h c s t (p::xs) q)
    (scan : RootScan x.h x.p h c s t u v (p::xs) q)
    (keep : Held a b (atOffer h u) (atOffer h v))
    (done : answered x h u i) (hit : i.getReg .x10 = 1) :
    JoinedHit x d w z (atOffer h u) i := by
  have view := origins.view live path st scan
  have reads := ((live.reach path).hit eq st scan).1
  have pass := st.right.row.paid.trans st.left.row.paid.symm
  have bit := st.right.bit.trans ((congrArg side st.step).trans st.left.bit.symm)
  obtain ⟨_,roots,_,_⟩ := scan.offer st.left.caller st.right.caller st.drawn pass bit
    st.source st.twins
  have tree : rootTree h = x.caller := by rw [eq,x.rootTree_eq]
  unfold answered at done
  rw [tree] at done
  obtain ⟨R,head⟩ := front.keptHead launch ready keep roots reads done hit
  obtain ⟨C,_⟩ := view.writeTable eq paid launch head
  obtain ⟨D,joined⟩ := (C.records front keep).joined front launch keep
  exact ⟨R,C,D,joined⟩

theorem JoinedHit.selected (out : JoinedHit x d w z s i) :
    CapIssue.SelectedAt x.entry x.h x.m (CapIssue.packetKey x.h x.roots) x.n i := by
  obtain ⟨R,_,_,join⟩ := out
  exact CapIssue.selected_of_joined (a := R.a) (o := R.o) R.offer R.reply R.unique join

#print axioms OwnerView.writeTable
#print axioms Origins.joinedHit
#print axioms JoinedHit.selected
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end

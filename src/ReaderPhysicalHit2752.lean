import ReaderPhysicalLive2752
import Uniform2752NonceOffered
import ReaderPhysicalUnique2752

/-! ReaderPhysicalHit2752.md and ReaderPhysicalCallback2752.md. Compare the two completed owner runs at their ring entry. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Issue (Prefix Endpoint ownerStop)
open Issue.Opening (Typed log_not_issued)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem sameOwnerEnd {q : Hash} {u s t : MachineState} {n m : ℕ}
    (l : Prefix image q ownerStop u s n) (a : Endpoint image ownerStop s)
    (r : Prefix image q ownerStop u t m) (b : Endpoint image ownerStop t) :
    s = t :=
  congrArg Prod.fst ((l.finish a (show n ≤ n+m by omega)).symm.trans
    (r.finish b (show m ≤ n+m by omega)))

open SignerLog.CapIssue (Arrived arrived_of_prefix)
open SignerLog.CapIssue.Payment (join)
open Stores.OwnerOffer (Children regs query)
open Stores.OwnerOffer.Callback (Done Veto status)

structure Reached (x : Paid) (a i t : MachineState) : Prop where
  prefixRun : ∃ n, Prefix image x.h ownerStop a i n
  arrived : Arrived x.t x.h i
  typed : Typed i
  exactReturn : i = t
  common : ∃ e n m, Endpoint image ownerStop e ∧ Prefix image x.h ownerStop i e n ∧
    Prefix image x.h ownerStop t e m

def ModelRun (x : Paid) (j : MachineState) : Prop :=
  Typed j ∧ ∃ n, good x.h ownerStop (.leaf x.p)
    (model x (Payment.result x .ht0).2.2) j n ∧ n + 84845 ≤ CYCLE_LIMIT

structure CallbackAt (x : Paid) (a b i s : MachineState) (h : Stores.Owner.Height)
    (A c : ℕ → ℕ) (L : Finset (Cache.Slot h)) : Prop where
  height : h = Attached.Route.height x.p
  run : ∃ v t, ReturnedOffer x v t ∧ Reached x a i t
  peer : ∃ other j, Held a b s other ∧ Roots h c s other ∧ _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Book A c L s other ∧
    Done x.caller other j (x.h (query other)) ∧ j.getReg .x10 = 1 ∧ ModelRun x j
  reads : OfferReads x s
  done : Done x.caller s i (x.h (query s))
  accepted : i.getReg .x10 = 1

theorem CallbackAt.selected {x : Paid} {a b i s : MachineState} {h : Stores.Owner.Height}
    {A c : ℕ → ℕ} {L : Finset (Cache.Slot h)} (hit : CallbackAt x a b i s h A c L) :
    status s (x.h (query s)) = 1 ∧ ¬ Veto s ∧ Children s (regs s) i := by
  have ok := hit.accepted
  cases hit.done.exit with
  | stop _ back => exact False.elim ((by decide : (1 : BitVec 64) ≠ 4) (ok.symm.trans back.2))
  | last _ _ back => exact False.elim ((by decide : (1 : BitVec 64) ≠ 0) (ok.symm.trans back.2))
  | resume _ _ go => exact False.elim ((by decide : (1 : BitVec 64) ≠ 0x2000) (ok.symm.trans go.src))
  | veto _ _ back => exact False.elim ((by decide : (1 : BitVec 64) ≠ 0) (ok.symm.trans back.2))
  | select yes good _ children => exact ⟨yes,good,children⟩

theorem ReturnedOffer.pairedHit {x : Paid} {v t : MachineState}
    (out : ReturnedOffer x v t) :
    ∃ a b m j, _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.PairedHit x a b m j ∧ ModelRun x j ∧ Reached x a m t := by
  have offer := out.offer
  obtain ⟨path,⟨l,r,n,ps,fields⟩,_⟩ := PathWire.Selected.witness offer
  have typed : Typed t := ⟨l,r,n,ps,PathWire.profile x.p,offer.ok.head.attach path,fields⟩
  obtain ⟨endState,_,pack,_,endpoint,yes,_⟩ := packed x.h t typed
  obtain ⟨d,w,u,s,_,_,launch,cut,front,_,_,pre,post,_⟩ := out
  have full := ((front.pre.trans pre).trans post).trans pack
  obtain ⟨z,a,b,f,rows⟩ := firstSeeksWithRows launch cut.facts.2.1
  obtain ⟨_,start,_⟩ := f.left
  obtain ⟨m,j,_,_,real,right,alt⟩ := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.pairedSeeksHit f rows launch (startupBanksOfPaid x).2
  rcases alt with ⟨success,typedRight,_,budget⟩ | ⟨k,_,retry,_⟩
  · have pathTo := (f.pre.trans start).trans real
    obtain ⟨e,_,tail,_,last,_⟩ := packed x.h m success.1
    have eq := sameOwnerEnd full endpoint (pathTo.trans tail) last
    subst e
    obtain ⟨_,toSeek,startCost⟩ := f.permittedRun
    have initial := goodTrans x.h ownerStop (.leaf x.p) _ _ _ _ _ f.jump toSeek
    have modelPath := goodTrans x.h ownerStop (.leaf x.p) _ _ _ _ _ initial right
    exact ⟨a,b,m,j,success.2,⟨typedRight,_,modelPath,by
      have room : 33688580 ≤ CYCLE_LIMIT := by decide
      omega⟩,⟨_,real⟩,join cut.facts.1 (arrived_of_prefix pathTo),
      success.1,(typedUnique pathTo ((front.pre.trans pre).trans post) success.1 typed).1,
      endState,_,_,endpoint,tail,pack⟩
  · obtain ⟨stop,tail,_,pc,_⟩ := ownerCut x.h m k retry
    have last : Endpoint image ownerStop stop := .inl (.inl pc)
    have eq := sameOwnerEnd full endpoint (((f.pre.trans start).trans real).trans tail) last
    rw [eq,log_not_issued stop pc] at yes
    contradiction

theorem ReturnedOffer.reachedHit {x : Paid} {v t : MachineState}
    (out : ReturnedOffer x v t) :
    ∃ a b m, _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Hit x a b m ∧ Reached x a m t := by
  obtain ⟨a,b,m,_,pair,_,run⟩ := out.pairedHit
  exact ⟨a,b,m,pair.left,run⟩

#print axioms ReturnedOffer.pairedHit

theorem ReturnedOffer.liveHit {x : Paid} {v t : MachineState}
    (out : ReturnedOffer x v t) :
    ∃ a b m, _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Hit x a b m := by
  obtain ⟨a,b,m,hit,_⟩ := out.reachedHit
  exact ⟨a,b,m,hit⟩

#print axioms CallbackAt.selected
#print axioms ReturnedOffer.reachedHit
#print axioms sameOwnerEnd
#print axioms ReturnedOffer.liveHit
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (height)

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid OrdinaryRows Front Retained CallbackAt ReturnedOffer)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (History)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem snapshotSize (p : P) : (width p).owners = (height p).count := by
  rw [ownerCount]
  unfold Physical.owners height
  split_ifs <;> first | rfl | omega

def Snapshot.Realized {p : P} (r : Snapshot p) (sk : SecretKey) (q : Hash) : Prop :=
  _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header p r.header ∧ History q p r.before r.kept r.after ∧
    ∃ (x : Paid) (a b i : MachineState) (A c : ℕ → ℕ),
      x.sk = sk ∧ x.h = q ∧ x.p = p ∧ CallbackAt x a b i r.after r.height A c r.kept ∧
      _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.OwnerView x A c r.kept r.after ∧ OrdinaryRows x r.before ∧
      ∃ d w z s i₀, Nonempty (Retained x d w z s i₀)

def Snapshot.ForPaid {p : P} (r : Snapshot p) (x : Paid) : Prop :=
  ∃ a b i A c, CallbackAt x a b i r.after r.height A c r.kept ∧
    _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.OwnerView x A c r.kept r.after

theorem snapshotOfReturned {x : Paid} {v t : MachineState} (receipt : ReturnedOffer x v t) :
    ∃ r : Snapshot x.p, r.Realized x.sk x.h ∧ r.ForPaid x := by
  obtain ⟨d,w,_,z,_,_,_,_,ret,_⟩ := receipt.keptHead
  obtain ⟨a,b,i,j,hit,modelRun,run⟩ := receipt.pairedHit
  obtain ⟨h,A,c,L,s,other,eq,view,held,roots,reads,done,yes,book,otherDone,ok⟩ := hit
  have keep : CallbackAt x a b i s h A c L :=
    ⟨eq,⟨v,t,receipt,run⟩,⟨other,j,held,roots,book,otherDone,ok,modelRun⟩,reads,done,yes⟩
  obtain ⟨before,hist,ordinary,_⟩ := view.origins.history
  let H := BitVec.ofNat 64 (256 * _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos x.p + 231)
  have tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header x.p H := by
    have bound := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos_lt x.p
    unfold _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header H
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have size : (width x.p).owners = h.count := eq.symm ▸ snapshotSize x.p
  exact ⟨⟨h,size,before,s,H,L⟩,
    ⟨tag,hist,x,a,b,i,A,c,rfl,rfl,rfl,keep,view,ordinary,d,w,z,v,t,⟨ret⟩⟩,
    a,b,i,A,c,keep,view⟩

theorem snapshotOfOffer {sk : SecretKey} {q : Hash} {p : P} (out : Offered sk q p) :
    ∃ r : Snapshot p, r.Realized sk q := by
  obtain ⟨x,v,t,rfl,rfl,rfl,_,receipt⟩ := out
  obtain ⟨r,real,_⟩ := snapshotOfReturned receipt
  exact ⟨r,real⟩

#print axioms snapshotOfReturned
#print axioms snapshotSize
#print axioms snapshotOfOffer
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count

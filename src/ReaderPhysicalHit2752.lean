import ReaderPhysicalLive2752
import Uniform2752NonceOffered
import SignLogA5Packed2752

/-! ReaderPhysicalHit2752.md. Compare the two completed owner runs at their ring entry. -/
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

theorem ReturnedOffer.liveHit {x : Paid} {v t : MachineState}
    (out : ReturnedOffer x v t) :
    ∃ a b m, Live.Hit x a b m := by
  have offer := out.offer
  obtain ⟨path,⟨l,r,n,ps,fields⟩,_⟩ := PathWire.Selected.witness offer
  have typed : Typed t := ⟨l,r,n,ps,PathWire.profile x.p,offer.ok.head.attach path,fields⟩
  obtain ⟨endState,_,pack,_,endpoint,yes,_⟩ := packed x.h t typed
  obtain ⟨d,w,u,s,_,_,launch,cut,front,_,_,pre,post,_⟩ := out
  have full := ((front.pre.trans pre).trans post).trans pack
  obtain ⟨z,a,b,f,rows⟩ := firstSeeksWithRows launch cut.facts.2.1
  obtain ⟨_,start,_⟩ := f.left
  obtain ⟨m,_,_,_,real,_,alt⟩ := Live.pairedSeeksHit f rows launch (startupBanksOfPaid x).2
  rcases alt with ⟨success,_⟩ | ⟨k,_,retry,_⟩
  · exact ⟨a,b,m,success.2⟩
  · obtain ⟨stop,tail,_,pc,_⟩ := ownerCut x.h m k retry
    have last : Endpoint image ownerStop stop := .inl (.inl pc)
    have eq := sameOwnerEnd full endpoint (((f.pre.trans start).trans real).trans tail) last
    rw [eq,log_not_issued stop pc] at yes
    contradiction

#print axioms sameOwnerEnd
#print axioms ReturnedOffer.liveHit
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (height)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (Packets)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Chain Live OrdinaryRows Front Retained)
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
  Chain.Header p r.header ∧ History q p r.before r.kept r.after ∧
    ∃ (x : Paid) (a b i : MachineState) (A c : ℕ → ℕ),
      x.sk = sk ∧ x.h = q ∧ x.p = p ∧ Live.Hit x a b i ∧
      Live.OwnerView x A c r.kept r.after ∧ OrdinaryRows x r.before ∧
      ∃ d w z s i₀, Nonempty (Retained x d w z s i₀)

theorem snapshotOfOffer {sk : SecretKey} {q : Hash} {p : P} (out : Offered sk q p) :
    ∃ r : Snapshot p, r.Realized sk q := by
  obtain ⟨x,v,t,rfl,rfl,rfl,_,receipt⟩ := out
  obtain ⟨d,w,_,z,_,_,_,_,_,ret,_⟩ := receipt.keptHead
  obtain ⟨a,b,i,hit⟩ := receipt.liveHit
  have keep := hit
  obtain ⟨h,A,c,L,s,_,eq,view,_⟩ := hit
  obtain ⟨before,hist,ordinary,_⟩ := view.origins.history
  let H := BitVec.ofNat 64 (256 * Packets.pos x.p + 231)
  have tag : Chain.Header x.p H := by
    have bound := Packets.pos_lt x.p
    unfold Chain.Header H
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have size : (width x.p).owners = h.count := eq.symm ▸ snapshotSize x.p
  exact ⟨⟨h,size,before,s,H,L⟩,tag,hist,x,a,b,i,A,c,rfl,rfl,rfl,keep,view,ordinary,d,w,z,v,t,⟨ret⟩⟩

#print axioms snapshotSize
#print axioms snapshotOfOffer
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count

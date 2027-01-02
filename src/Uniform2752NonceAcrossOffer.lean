import Uniform2752NonceMixedTrace
import Uniform2752NonceAcrossBudget
import Uniform2752NonceOwnerPublic
import Uniform2752NonceMixedSeek

/-! Retain the actual callback exits. See NonceAcrossOffer2752 and NonceMixedHit2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.OwnerOffer (Tree query)
open Stores.OwnerOffer.Callback (Done)
open Cache (Slot Paired Hot)
open Uniform2752.Digest (Place)

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {p : Place} {g : Hash} {h : Height} {s t i j : MachineState} {n : ℕ}

theorem GoodAt.singleton {K : Slot h → Prop} {q : Query}
    (path : Chain.Listed p g t j n [q]) (pub : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt p q) :
    GoodAt p g K t j n := by
  refine ⟨path.1,[q],path.2.1,?_⟩
  intro a mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨(path.2.2 _ mem).1,.inl pub⟩

theorem GoodAt.offerHit {L : Finset (Slot h)} {l : Tree} {ans : BitVec 256}
    (pair : Paired L s t) (done : Done l s i ans) (loc : OfferAt p t)
    (path : Chain.Listed p g t j n [query t]) :
    (∀ z ∈ L, Hot i z) ∧ GoodAt p g (Hot (d := h) i) t j n := by
  refine ⟨?_,GoodAt.singleton path (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicOffer loc)⟩
  intro z mem
  unfold Hot
  rw [(Cache.Keep.offer L done.frame).flags]
  exact (pair.left z).mpr mem

#print axioms GoodAt.singleton
#print axioms GoodAt.offerHit
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (slots credit pad Ready creditResume)
open Stores.OwnerOffer (Tree count query)
open Stores.OwnerOffer.Callback (Done Back Resume)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

private theorem backOne {l : Tree} {s t : MachineState} {a : BitVec 256}
    (done : Done l s t a) (ok : t.getReg .x10 = 1) : Back l t 1 := by
  cases done.exit with
  | stop _ back => exact False.elim ((by decide : (1 : BitVec 64) ≠ 4) (ok.symm.trans back.2))
  | last _ _ back => exact False.elim ((by decide : (1 : BitVec 64) ≠ 0) (ok.symm.trans back.2))
  | resume _ _ go => exact False.elim ((by decide : (1 : BitVec 64) ≠ 0x2000) (ok.symm.trans go.src))
  | veto _ _ back => exact False.elim ((by decide : (1 : BitVec 64) ≠ 0) (ok.symm.trans back.2))
  | select _ _ back _ => exact back

theorem acrossOffer {x : Paid} {oracle : Hash} {a b b₀ d w u z s t : MachineState}
    {y L R : ℕ} {h : Stores.Owner.Height} {c : ℕ → ℕ}
    (f : Front x d w y u z a b₀) (launch : Launch x d w) (start : LocalSeek x.p y b)
    (publicEq : ∀ Q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p Q → oracle Q = x.h Q)
    (k : Held a b s t) (p : Roots h c s t)
    (l : Station x.caller s) (r : Station x.caller t) (more : count s ≠ 0)
    (ml : 84845 ≤ L) (mr : 84845 ≤ R)
    (select : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      i.getReg .x10 = 1 → j.getReg .x10 = 1 → (OfferReads x s ∧ OfferReads x t) ∧
        (Issue.Opening.Typed i → SuccessAt x a b i j))
    (again : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      Resume x.caller s i → Resume x.caller t j → Held a b i j → j.pc = i.pc →
      j.getMem 0x2008 = i.getMem 0x2008 → slots i < slots s →
      AcrossBudget x oracle a b i j (L+credit i) (R+credit j)) :
    AcrossBudget x oracle a b s t (L+credit s) (R+credit t) := by
  obtain ⟨ls,rs,agree⟩ := p.agree (mixedOffer f start) k
  have left : Ready x.caller s :=
    ⟨l.pc,l.ctrl,l.link,l.stack,more,ls,fun m hm n hn => k.ltables.1 m hm n hn⟩
  have right : Ready x.caller t :=
    ⟨r.pc,r.ctrl,r.link,r.stack,by rw [k.number]; exact more,rs,
      fun m hm n hn => k.rtables.1 m hm n hn⟩
  have loc := start.pos.move k.right
  have small' : pad t < 14 := by unfold pad; rw [agree.pad]; exact k.small
  have lr := left.reserve k.small
  have rr := right.reserve small'
  obtain ⟨i,m,path,li,cheap,_,_,first⟩ := left.goodTotal (f.offers.1.move k.left) x.h
  obtain ⟨j,n,other,rj,cheap',_,_,second⟩ := right.goodTotal loc oracle
  rw [publicEq _ (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicOffer loc)] at second cheap'
  rcases agree.pairedBack first second with ⟨one,two⟩ | ⟨dn,dn',hit | resume⟩
  · exact ⟨i,j,m,n,path,other,.inl ⟨one,two,by omega,by omega⟩⟩
  · obtain ⟨⟨v,_⟩,cert⟩ := select i j dn dn' hit.1 hit.2
    have ring := f.ringFields (PathWire.profile x.p)
    have bounds := f.sources launch ring k.left (v.bounds.opening (k.lh.next f.choicesAtSeek))
    have typed := ((f.saved launch).menu k.left).typed (hash := x.h) (f.header k.left) dn
      hit.1 ls v.links v.menu v.small (bounds.ranges _)
    exact ⟨i,j,m,n,path,other,.inr ⟨cert typed,backOne dn hit.1,backOne dn' hit.2,by omega,by omega⟩⟩
  · obtain ⟨back,back',zero⟩ := resume
    obtain ⟨cost,dec,lim⟩ := creditResume left dn zero k.small li cheap
    have cost' := (creditResume right dn' ((agree.statusEq x.h).trans zero) small' rj cheap').1
    obtain ⟨num,pads⟩ := agree.after dn dn'
    have tail := again i j dn dn' back back'
      (k.move (.callback dn.frame) (.callback dn'.frame) num pads lim)
      (by rw [back'.pc,back.pc,p.pass])
      (by rw [back'.pos,back.pos,k.lp,k.rp,(mixedInitial f start).position]) (by omega)
    exact tail.prepend path other (by omega) (by omega)

#print axioms backOne
#print axioms acrossOffer
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live

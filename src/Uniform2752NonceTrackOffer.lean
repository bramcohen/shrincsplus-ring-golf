import Uniform2752NonceTrackBudget

/-! NonceTrackedBoundary2752. -/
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

private theorem offerBound {i c k L : Nat} (cost : i ≤ 12265) (reserve : 12265 ≤ c)
    (room : k ≤ L) : i+k ≤ L+c := by
  rw [Nat.add_comm i]
  exact Nat.add_le_add room (Nat.le_trans cost reserve)

private theorem resumeBound {i d c L : Nat} (cost : i+d ≤ c) : i+(L+d) ≤ L+c := by
  rw [Nat.add_left_comm]
  exact Nat.add_le_add_left cost L

theorem trackOffer {x : Paid} {oracle : Hash} {a b b₀ d w u z s t : MachineState}
    {y L R : ℕ} {h : Stores.Owner.Height} {C : Finset (Cache.Slot h)} {c : ℕ → ℕ}
    (f : Front x d w y u z a b₀) (launch : Launch x d w) (start : LocalSeek x.p y b)
    (publicEq : ∀ Q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p Q → oracle Q = x.h Q)
    (k : Held a b s t) (p : Roots h c s t) (live : Cache.Paired C s t)
    (l : Station x.caller s) (r : Station x.caller t) (more : count s ≠ 0)
    (ml : 84845 ≤ L) (mr : 84845 ≤ R)
    (select : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      i.getReg .x10 = 1 → j.getReg .x10 = 1 → (OfferReads x s ∧ OfferReads x t) ∧
        (Issue.Opening.Typed i → SuccessAt x a b i j))
    (again : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      Resume x.caller s i → Resume x.caller t j → Held a b i j → j.pc = i.pc →
      j.getMem 0x2008 = i.getMem 0x2008 → slots i < slots s →
      TrackBudget C x oracle a b i j (L+credit i) (R+credit j)) :
    TrackBudget C x oracle a b s t (L+credit s) (R+credit t) := by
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
  obtain ⟨j,n,other,rj,cheap',_,_,second⟩ := right.listedTotal loc oracle
  rw [publicEq _ (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicOffer loc)] at second cheap'
  rcases agree.pairedBack first second with ⟨one,two⟩ | ⟨dn,dn',hit | resume⟩
  · exact ⟨i,j,m,n,path,other.goodPath,.inl ⟨one,two,
      offerBound li lr (Nat.le_trans (by decide : 4 ≤ 84845) ml),
      offerBound rj rr (Nat.le_trans (by decide : 4 ≤ 84845) mr)⟩⟩
  · obtain ⟨⟨v,_⟩,cert⟩ := select i j dn dn' hit.1 hit.2
    have ring := f.ringFields (PathWire.profile x.p)
    have bounds := f.sources launch ring k.left (v.bounds.opening (k.lh.next f.choicesAtSeek))
    have typed := ((f.saved launch).menu k.left).typed (hash := x.h) (f.header k.left) dn
      hit.1 ls v.links v.menu v.small (bounds.ranges _)
    exact ⟨i,j,m,n,path,other.goodPath,.inr ⟨cert typed,backOne dn hit.1,backOne dn' hit.2,
      offerBound li lr ml,offerBound rj rr mr,
      GoodAt.offerHit live dn loc other⟩⟩
  · obtain ⟨back,back',zero⟩ := resume
    obtain ⟨cost,dec,lim⟩ := creditResume left dn zero k.small li cheap
    have cost' := (creditResume right dn' ((agree.statusEq x.h).trans zero) small' rj cheap').1
    obtain ⟨num,pads⟩ := agree.after dn dn'
    have tail := again i j dn dn' back back'
      (k.move (.callback dn.frame) (.callback dn'.frame) num pads lim)
      (by rw [back'.pc,back.pc,p.pass])
      (by rw [back'.pos,back.pos,k.lp,k.rp,(mixedInitial f start).position])
      (Nat.lt_of_succ_le (Nat.le_of_eq dec))
    exact tail.prepend path (GoodAt.singleton other (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicOffer loc))
      (fun _ hz => hz) (resumeBound cost) (resumeBound cost')

#print axioms offerBound
#print axioms resumeBound
#print axioms backOne
#print axioms trackOffer
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live

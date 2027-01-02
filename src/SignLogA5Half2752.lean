import SignLogA5HalfChain2752

/-! See SignLogA5Half2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open Cache (Slot Paired Meta addrOf halfSlot quarterSlot halfAddr quarterAddr credit)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {hdr : Word} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25} {l r : Fin 5}

structure Begin (o i k : ℕ) (s t : MachineState) : Prop where
  pcAt : t.pc = pc 9
  live : Live o i k (header s) t
  regs : RegsPreserved (.x8 :: scratch) s t
  frame : FrameAt o i s t
  outside : ∀ z : Word, 0x2060 ≤ z.toNat → t.getMem z = s.getMem z

theorem beginRun {a b c : ℕ} (q : Hash) (p : Place) (hp : s.pc = pc 0)
    (r : Input a b c s) (key : s.getReg .x8 = w c) :
    ∃ t, GoodBlocks q ownerStop (.leaf p) s t 9 0 ∧ Begin a b c s t := by
  have a := symRun_sound Signer.MenuMiss.init (here 0 9 (by decide)) s hp (by
    simp only [Result.obligs,Signer.MenuMiss.init.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.state,r.src]
    decide)
  let t := Signer.MenuMiss.init.res.toState s
  have set (z : Word) : t.getMem z = if z = 0x2010 then 0 else
      if z = 0x2000 then header s else s.getMem z := by
    simp only [t,Result.toState_getMem,Signer.MenuMiss.init.res,memEval,Addr.eval,E.eval,BinOp.eval,r.state,r.src,header]
    rfl
  have endPC : t.pc = pc 9 := rfl
  have pre := QuarterPath.quietBlocks p q a (by rw [hp]; decide +kernel) (by change ¬ Direct.inside Issue.OwnerExit.windows t.pc; rw [endPC]; decide)
  refine ⟨t,pre,rfl,⟨⟨r.ho,r.hi,r.hk,r.state,r.radix,r.mode,r.owner,r.src,r.len,r.dst,
    r.base,r.side,r.ptr⟩,?_,?_,?_⟩,SymState.regsPreserved rfl _ _,?_,?_⟩
  · change (s.getReg .x8 <<< (1:Nat)) + w 0xffb400 = _
    rw [key,shl,pow_one,add,table,show c*2+0xffb400 = 0xffb400+2*c by omega]
  · rw [set,if_neg (by decide),if_pos rfl]
  · rw [set,if_pos rfl]
  · intro z hz
    have small : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat := by
      unfold SafeAt Safe menu at hz
      omega
    rw [set,if_neg (by rintro rfl; exact absurd small (by decide)),
      if_neg (by rintro rfl; exact absurd small (by decide))]
  · intro z hz
    rw [set,if_neg (by rintro rfl; exact absurd hz (by decide)),
      if_neg (by rintro rfl; exact absurd hz (by decide))]

theorem Begin.cache {x y z : ℕ} (a : Begin x y z s t) (L : Finset (Slot h)) :
    Cache.Keep L s t := Cache.Keep.region _ (fun z lo _ => a.outside z (by omega))

private theorem finishedHalf {a b c : ℕ} (first : Begin a b c s t)
    (holds : Hold a b t u) (last : u.pc = 0x6f50)
    (points : Points a b c u (left s a b c) (right s a b c))
    (flag : u.getMem (half a b c+56) = 131) : Filled a b c s u := by
  have m := first.frame.trans holds.mem
  refine ⟨last,?_,m.frame,m,holds.head.trans first.live.head,holds.pad.trans first.live.pad,points,flag⟩
  intro z hz
  exact (holds.reg z (fun h => hz (List.mem_cons_of_mem _ h))).trans (first.regs z hz)

theorem fillBothBlocks (q : Hash) (data : MenuData h s t) (cache : Paired L s t)
    (cold : halfSlot o i k ∉ L) (a : Input o.val i.val k.val s) (b : Input o.val i.val k.val t)
    (pcA : s.pc = 0x6e30) (pcB : t.pc = 0x6e30)
    (keyA : s.getReg .x8 = w k.val) (keyB : t.getReg .x8 = w k.val)
    (localA : OfferAt p s) (localB : OfferAt p t)
    (hn : ∀ j < 2, nonce s k.val j < 5) (hd : ∀ j < 2, degree s j ≤ 7) :
    ∃ u v len M blocks,
      GoodBlocks q ownerStop (.leaf p) s u len blocks ∧ GoodBlocks q ownerStop (.leaf p) t v len blocks ∧
      Cache.blockCredit M + blocks = Cache.blockCredit L ∧
      Paired M u v ∧ L ⊆ M ∧ halfSlot o i k ∈ M ∧ len + credit M ≤ 72 + credit L ∧
      Filled o.val i.val k.val s u ∧ Filled o.val i.val k.val t v := by
  obtain ⟨x,pre,A⟩ := beginRun q p pcA a keyA
  obtain ⟨y,pre',B⟩ := beginRun q p pcB b keyB
  have stage := cache.move (A.cache L) (B.cache L)
  have same := data.move (QuarterPath.copy A.frame a.ho) (QuarterPath.copy B.frame b.ho)
  have tag := Chain.header localA
  have equal : header t = header s := BitVec.eq_of_toNat_eq ((Chain.header localB).trans tag.symm)
  have rb := B.live
  rw [equal] at rb
  let m : Fin 5 := ⟨nonce s k.val 0,hn 0 (by decide)⟩
  let n : Fin 5 := ⟨nonce s k.val 1,hn 1 (by decide)⟩
  obtain ⟨c,d,len,N,children,one,two,childDebit,mid,sub,hl,hr,free,cost,pcC,pcD,hc,he,lc,ld⟩ :=
    linkBoth (l := m) (r := n) q tag same stage cold A.live rb A.pcAt B.pcAt
      (A.frame.nonce_eq a.ho a.hk (by decide)) (A.frame.nonce_eq a.ho a.hk (by decide))
      (by rw [A.frame.degree_eq]; exact hd 1 (by decide))
  have next := QuarterPath.heldData same a.ho hc he
  obtain ⟨u,v,post,post',cert,pu,pv,hu,hv,lu,lv,fu,fv⟩ :=
    complete q tag next mid free (A.live.keep hc) (rb.keep he) pcC pcD
      (by rw [hc.mem.degree_eq,A.frame.degree_eq]; exact hd 0 (by decide)) hl hr lc ld
  have price := Cache.consume free
  have halfDebit := Cache.blockCredit_consume free
  refine ⟨u,v,9+len+254,insert (halfSlot o i k) N,children+8,
    by simpa only [Nat.zero_add] using (pre.trans one).trans post,
    by simpa only [Nat.zero_add] using (pre'.trans two).trans post',by omega,
    cert,fun _ hx => Finset.mem_insert.mpr (.inr (sub hx)),Finset.mem_insert_self _ _,by omega,
    finishedHalf A (hc.trans hu) pu lu fu,finishedHalf B (he.trans hv) pv ?_ fv⟩
  rw [left,right,commonNonce data.high k.isLt (show 0 < 2 by decide),
    commonNonce data.high k.isLt (show 1 < 2 by decide)]
  exact lv

theorem fillBoth (q : Hash) (data : MenuData h s t) (cache : Paired L s t)
    (cold : halfSlot o i k ∉ L) (a : Input o.val i.val k.val s) (b : Input o.val i.val k.val t)
    (pcA : s.pc = 0x6e30) (pcB : t.pc = 0x6e30)
    (keyA : s.getReg .x8 = w k.val) (keyB : t.getReg .x8 = w k.val)
    (localA : OfferAt p s) (localB : OfferAt p t)
    (hn : ∀ j < 2, nonce s k.val j < 5) (hd : ∀ j < 2, degree s j ≤ 7) :
    ∃ u v len M, good q ownerStop (.leaf p) s u len ∧ good q ownerStop (.leaf p) t v len ∧
      Paired M u v ∧ L ⊆ M ∧ halfSlot o i k ∈ M ∧ len + credit M ≤ 72 + credit L ∧
      Filled o.val i.val k.val s u ∧ Filled o.val i.val k.val t v := by
  obtain ⟨u,v,len,M,_,path,other,_,rest⟩ :=
    fillBothBlocks q data cache cold a b pcA pcB keyA keyB localA localB hn hd
  exact ⟨u,v,len,M,path.good,other.good,rest⟩

#print axioms beginRun
#print axioms Begin.cache
#print axioms fillBoth
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath

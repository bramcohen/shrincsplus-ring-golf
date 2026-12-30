import SignLogCapMenuSilent2752
import SignLogCapMenuFrozen2752
import SignLogCapMenuDescend2752
import SignLogCapMenuFront2752

/-! See docs/reduction/SignLogCapChildMenu2752.md. Retain the cache frame
and both input registers from SignMenuMiss2752. -/
namespace Alias29.U2752.Signer.MenuMiss
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogHeads.Bucket.Site.ChildInsert (Key CacheOK Frozen Silent Retained quarterValue)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {s t entry : MachineState} {o i k j n : Nat} {q : Hash} {hdr x y : Word}

theorem prepareSilent (hp : s.pc = pc 0) (r : Input o i k s) (key : s.getReg .x8 = w k) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = pc 9 ∧ Live o i k (header s) t ∧
      RegsPreserved (.x8 :: scratch) s t ∧ FrameAt o i s t ∧ Silent s t := by
  have a := symRun_sound init (here 0 9 (by decide)) s hp (by
    simp only [Result.obligs,init.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.state,r.src]
    decide)
  let t := init.res.toState s
  have set (z : Word) : t.getMem z = if z = 0x2010 then 0 else
      if z = 0x2000 then header s else s.getMem z := by
    simp only [t,Result.toState_getMem,init.res,memEval,Addr.eval,E.eval,BinOp.eval,r.state,r.src,header]
    rfl
  refine ⟨_,a,rfl,⟨⟨r.ho,r.hi,r.hk,r.state,r.radix,r.mode,r.owner,r.src,r.len,r.dst,
    r.base,r.side,r.ptr⟩,?_,?_,?_⟩,SymState.regsPreserved rfl _ _,?_,?_⟩
  · change (s.getReg .x8 <<< (1:Nat)) + w 0xffb400 = _
    rw [key,shl,pow_one,add,table,show k*2+0xffb400 = 0xffb400+2*k by omega]
  · rw [set,if_neg (by decide),if_pos rfl]
  · rw [set,if_pos rfl]
  · intro z hz
    have small : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat := by
      unfold SafeAt Safe menu at hz
      omega
    rw [set,if_neg (by rintro rfl; exact absurd small (by decide)),
      if_neg (by rintro rfl; exact absurd small (by decide))]

  · apply Silent.outside
    intro z lo hi
    rw [set,if_neg (by rintro rfl; exact absurd lo (by decide)),
      if_neg (by rintro rfl; exact absurd lo (by decide))]

theorem halfSetup (r : Live o i k hdr s) (hp : s.pc = pc 61)
    (hd : degree s 0 ≤ 7) (cx : Cell o i x) (cy : Cell o i y) (p : Points o i k s x y) :
    ∃ u, Steps image s 11 11 u ∧ Hold o i s u ∧ u.mem = s.mem ∧
      u.getReg .x6 = x ∧ u.getReg .x7 = y ∧ u.getReg .x1 = 0x6f50 ∧
      MenuChain.Ready u hdr (parent o i) (degree s 0) 0 (half o i k) := by
  have c := half_cell r.ho r.hi r.hk
  have a := symRun_sound join (here 61 11 (by decide)) s hp (by
    simp only [Result.obligs,join.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.state,r.ptr,c.aligned,
      true_and]
    repeat' first | apply And.intro | exact c.valid _ _ (by decide) (by decide) (by decide) | decide)
  let u := join.res.toState s
  have hold : Hold o i s u := ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl,rfl,rfl⟩
  have left : u.getReg .x6 = x := by
    change (extractWord32 (s.getMem (s.getReg .x31+w 48)) 0).zeroExtend 64 = _
    rw [r.ptr,← show links o i k = half o i k + w 48 from rfl,p.1,cx.load32]
  have right : u.getReg .x7 = y := by
    change (extractWord32 (s.getMem (s.getReg .x31+w 48)) 1).zeroExtend 64 = _
    rw [r.ptr,← show links o i k = half o i k + w 48 from rfl,p.2,cy.load32]
  have ready : MenuChain.Ready u hdr (parent o i) (degree s 0) 0 (half o i k) := by
    refine ⟨rfl,(show (0x6f50 : Word).toNat % 2 = 0 by decide),(r.keep hold).ports,?_,?_,c.span.1,c.span.2,r.ptr,?_,?_,
      degreeLoad r.state 0,hd,rfl⟩
    · rw [left]
      exact ⟨cx.aligned,by have := cx.span.1.2; omega⟩
    · rw [right]
      exact ⟨cy.aligned,by have := cy.span.1.2; omega⟩
    · change (s.getReg .x9 <<< (15:Nat)) + (s.getReg .x21 <<< (14:Nat)) + w 256 =
        w (parent o i)
      rw [r.owner,r.side,shl,shl,add,add,parent]
    · have := r.ho
      have := r.hi
      unfold parent
      omega
  exact ⟨u,a,hold,rfl,left,right,rfl,ready⟩

theorem halfPrefix (r : Live o i k (header entry) s) (hp : s.pc = pc 61)
    (hd : degree entry 0 ≤ 7) (frozen : Frozen entry s) (act : o < 2^(entry.getMem 4376).toNat) (cache : CacheOK q entry s)
    (cold : s.getMem (half o i k+56) = 0)
    (points : Points o i k s (left entry o i k) (right entry o i k))
    (live : ∀ e : Fin 2, nonce entry k e < 5 ∧
      s.getMem (quarter o i e (nonce entry k e)+56) ≠ 0) :
    ∃ t, Prefix SignerLog.image q ownerStop s t 254 ∧ t.pc = 0x6f50 ∧ Hold o i s t ∧
      Points o i k t (left entry o i k) (right entry o i k) ∧
      t.getMem (half o i k+56) = 131 ∧ CacheOK q entry t ∧ Retained s t := by
  have cell (e : Fin 2) := quarter_cell r.ho r.hi e.isLt (live e).1
  obtain ⟨u,a,hold,mem,lft,rgt,ret,ready⟩ := halfSetup r hp
    (by rw [frozen.degree_eq]; exact hd) (cell 0) (cell 1) points
  rw [frozen.degree_eq] at ready
  obtain ⟨t,run,out⟩ := MenuChain.prefixRun q ready
  have h := after_call (half_cell r.ho r.hi r.hk) ready.ports out
  have loaded (e : Fin 2) :
      MenuChain.load u (quarter o i e (nonce entry k e)) = (quarterValue q entry o i e k).1 := by
    let key := Key.quarterKey ⟨o,r.ho⟩ ⟨i,r.hi⟩ e ⟨_,(live e).1⟩
    have keep := (Silent.same mem).keep
    exact ((cache key act (live e).2).1.keep keep key.slot (live e).2).1
  let key := Key.halfKey ⟨o,r.ho⟩ ⟨i,r.hi⟩ ⟨k,r.hk⟩
  have eq : MenuChain.spec q u (header entry) (parent o i) (degree entry 0) 0 =
      key.value q entry := by
    unfold MenuChain.spec
    rw [lft,rgt,loaded 0,loaded 1]
    rfl
  rw [eq] at out
  have silent := Silent.same mem
  have link : key.linked entry s := ⟨points,live⟩
  have ku := Key.linked_keep link (congrFun mem _) silent.keep
  have zero : ¬ key.live u := fun nz => nz ((congrFun mem _).trans cold)
  obtain ⟨ok,_,keep⟩ := (silent.cache cache).fill zero ku out
  have pre := SignerLog.Scan.TargetStages.Issue.Menu.Front.halfCall.run q a
    (by rw [hp]; decide) (by rw [hp]; decide)
  refine ⟨t,pre.trans run,out.pc.trans ret,hold.trans h,?_,out.flag,ok,silent.keep.trans keep⟩
  have l : t.getMem (links o i k) = s.getMem (links o i k) := out.links.trans (congrFun mem _)
  rw [Points,l]
  exact points

end Alias29.U2752.Signer.MenuMiss

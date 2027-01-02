import SignLogCapMenuFinish2752
import SignLogCapMenuSilent2752
import SignLogCapMenuFrozen2752
import SignLogCapMenuFill2752

namespace Alias29.U2752.Signer.Scan.Stores.Menu.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid ptr)
open LogHeads.Bucket.Site.ChildInsert (Frozen Silent)
variable {s t u entry : MachineState} {g : Args} {i : Nat} {q : Hash}

def Stable (s t : MachineState) :=
  ∀ z : Word, z.toNat < 0x1928 ∨ 0x800000 ≤ z.toNat → t.getMem z = s.getMem z

theorem Stable.key (f : Stable s t) (v : Valid g) (hi : i < 2) :
    t.getByte (g.table i) = s.getByte (g.table i) := by
  rw [MachineState.getByte,f]
  · rfl
  right
  rw [alignToDword_toNat,v.table_nat hi]
  omega

theorem Stable.ptr (f : Stable s t) (v : Valid g) (hi : i < 2) :
    Cached.ptr g t i = Cached.ptr g s i := by rw [Cached.ptr,Cached.ptr,f.key v hi]

theorem Stable.bounds (f : Stable s t) (v : Valid g) (b : Bounds g s) : Bounds g t := by
  constructor
  · intro j hj
    rw [f.key v hj]
    exact b.half_index j hj
  · intro k hk j hj
    have high : 0x800000 ≤ (alignToDword (MenuMiss.table k + MenuMiss.w j)).toNat := by
      rw [MenuMiss.table,MenuMiss.add,alignToDword_toNat,MenuMiss.w,bv_ofNat_toNat_of_lt (by omega)]
      omega
    rw [MenuMiss.nonce,MachineState.getByte,f _ (.inr high)]
    exact b.nonce k hk j hj
  · intro j hj
    rw [MenuMiss.degree,f _ (.inl (by decide))]
    exact b.degree j hj

theorem link_ne (v : Valid g) (z : Word)
    (out : z.toNat < 0x1928 ∨ 0x800000 ≤ z.toNat) : z ≠ g.dest+16 := by
  rintro rfl
  rw [v.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at out
  have lo := v.lo
  have hi := v.hi
  omega

theorem safe (v : Valid g) (z : Word)
    (out : z.toNat < 0x1928 ∨ 0x800000 ≤ z.toNat) : MenuMiss.Safe g.owner.toNat z := by
  have := v.owner
  unfold MenuMiss.Safe MenuMiss.menu
  omega

theorem write_stable (v : Valid g) (hi : i < 2) (w : Cached.Write g i s t) : Stable s t :=
  fun z hz => w.other v hi z (link_ne v z hz)

theorem asWord (x : Word) : x = MenuMiss.w x.toNat := by
  rw [MenuMiss.w,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem ownerBase (g : Args) : g.base = MenuMiss.w (MenuMiss.menu g.owner.toNat) := by
  have e := asWord g.owner
  change (g.owner <<< (13:Nat)) + MenuMiss.w 0x80000 = _
  conv_lhs => rw [e,MenuMiss.shl,MenuMiss.add]
  rw [MenuMiss.menu,show g.owner.toNat*2^13+0x80000 = 0x80000+8192*g.owner.toNat by omega]

theorem selected (v : Valid g) (hi : i < 2) (s : MachineState) :
    Cached.ptr g s i = MenuMiss.half g.owner.toNat i (s.getByte (g.table i)).toNat := by
  have := v.owner
  apply BitVec.eq_of_toNat_eq
  rw [Cached.ptr,v.half_nat hi,MenuMiss.half,MenuMiss.w,MenuMiss.menu,
    bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem returned {k : Nat} (c : Cached.Side g i s)
    (out : MenuMiss.Filled g.owner.toNat i k s t) :
    Cached.Side g i t ∧ Cached.WalkRegs s t :=
  ⟨⟨⟨⟨(out.regs _ (by decide)).trans c.state,(out.regs _ (by decide)).trans c.mode,
    (out.regs _ (by decide)).trans c.src,(out.regs _ (by decide)).trans c.len,
    (out.regs _ (by decide)).trans c.dst⟩,(out.regs _ (by decide)).trans c.radix,
    (out.regs _ (by decide)).trans c.owner,(out.regs _ (by decide)).trans c.base,
    (out.regs _ (by decide)).trans c.dest⟩,(out.regs _ (by decide)).trans c.side,
    (out.regs _ (by decide)).trans c.table⟩,⟨out.regs _ (by decide),out.regs _ (by decide)⟩⟩

structure Advanced (g : Args) (i : Nat) (s t : MachineState) : Prop where
  pc : t.pc = if i = 0 then 0x6e00 else 0x6f60
  side : Cached.Side g (i+1) t
  mem : ∃ a, Cached.Write g i s a ∧ MenuMiss.FrameAt g.owner.toNat i a t
  walk : Cached.WalkRegs s t

theorem Advanced.other (a : Advanced g i s t) (v : Valid g) (hi : i < 2)
    (z : Word) (hz : MenuMiss.SafeAt g.owner.toNat i z) (ne : z ≠ g.dest+16) :
    t.getMem z = s.getMem z := by
  obtain ⟨u,w,f⟩ := a.mem
  exact (f _ hz).trans (w.other v hi z ne)

theorem Advanced.stable (a : Advanced g i s t) (v : Valid g) (hi : i < 2) :
    Stable s t := fun z hz => a.other v hi z (.inl (safe v z hz)) (link_ne v z hz)

theorem Advanced.saved (a : Advanced g i s t) (v : Valid g) (hi : i < 2) :
    Cached.saved t = Cached.saved s := by
  obtain ⟨u,w,f⟩ := a.mem
  rw [← w.saved v hi]
  unfold Cached.saved
  repeat' rw [f _ (Or.inl (Or.inl (by decide)))]

theorem read_link (v : Valid g) (f : MenuMiss.FrameAt g.owner.toNat i s t)
    (j : Nat) (hj : j < 2) : t.getWord32 (g.link j) = s.getWord32 (g.link j) := by
  unfold MachineState.getWord32
  rw [f]
  left; right
  have := v.owner
  have := v.lo
  rw [alignToDword_toNat,v.link_nat hj]
  unfold MenuMiss.menu
  omega

theorem Advanced.word (a : Advanced g i s t) (v : Valid g) (hi : i < 2) :
    t.getWord32 (g.link i) = (Cached.ptr g s i).truncate 32 := by
  obtain ⟨u,w,f⟩ := a.mem
  exact (read_link v f i hi).trans w.word

theorem Advanced.preserve (a : Advanced g 1 s t) (v : Valid g) :
    t.getWord32 (g.link 0) = s.getWord32 (g.link 0) := by
  obtain ⟨u,w,f⟩ := a.mem
  exact (read_link v f 0 (by decide)).trans (Cached.first_survives v w)

theorem away (v : Valid g) (z : Word) (hz : z.toNat < 0x100000 ∨ 0x800000 ≤ z.toNat) :
    z ≠ g.dest+16 := by
  rintro rfl
  rw [v.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at hz
  have := v.lo
  have := v.hi
  omega

theorem silent (v : Valid g) (hi : i < 2) (w : Cached.Write g i s t) : Silent s t :=
  Silent.outside fun z _ h => w.other v hi z (away v z (.inl h))

theorem frozenWrite (v : Valid g) (hi : i < 2) (w : Cached.Write g i s t)
    (f : Frozen entry s) : Frozen entry t :=
  fun z hz => (w.other v hi z (away v z (by omega))).trans (f z hz)

theorem Advanced.frozen (a : Advanced g i s t) (v : Valid g) (hi : i < 2)
    (f : Frozen entry s) : Frozen entry t := by
  obtain ⟨_,w,mem⟩ := a.mem
  exact (frozenWrite v hi w f).move mem.frame v.owner
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid ptr)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogHeads.Bucket.Site.ChildInsert (Frozen Silent Retained CacheOK half_slot)
variable {s t u entry : MachineState} {g : Args} {i : Nat} {q : Hash}

theorem advance (pc : s.pc = 0x6e00) (v : Valid g) (b : Bounds g s) (hi : i < 2)
    (c : Cached.Side g i s) (frozen : Frozen entry s) (act : g.owner.toNat < 2^(entry.getMem 4376).toNat) (cache : CacheOK q entry s) :
    ∃ t n, n ≤ 817 ∧ Prefix SignerLog.image q ownerStop s t n ∧ Advanced g i s t ∧
      CacheOK q entry t ∧ LogHeads.Bucket.Site.ChildInsert.Retained s t ∧ t.getMem (Cached.ptr g s i + 56) ≠ 0 := by
  obtain ⟨a,ea,pa,ca,w,x,y,xa⟩ := Cached.side_walk pc v c hi
  have pre := SignerLog.Scan.TargetStages.Issue.Menu.Front.side.run q ea
    (by rw [pc]; decide) (by rw [pc]; decide)
  have sa := silent v hi w
  let k := (s.getByte (g.table i)).toNat
  have hk : k < 25 := b.half_index i hi
  have addr : Cached.ptr g s i = MenuMiss.half g.owner.toNat i k := selected v hi s
  have slot := half_slot v.owner hi hk
  have flag : a.getMem (Cached.ptr g s i+56) = s.getMem (Cached.ptr g s i+56) := by
    rw [addr]; exact sa.flags _ slot
  have route : ∃ u n, n ≤ 801 ∧ Prefix SignerLog.image q ownerStop a u n ∧ u.pc = 0x6f50 ∧
      Cached.Side g i u ∧ MenuMiss.FrameAt g.owner.toNat i a u ∧ Cached.WalkRegs a u ∧
      CacheOK q entry u ∧ LogHeads.Bucket.Site.ChildInsert.Retained a u ∧ u.getMem (Cached.ptr g s i + 56) ≠ 0 := by
    split at pa
    next cold =>
      have r : MenuMiss.Input g.owner.toNat i k a :=
        ⟨v.owner,hi,hk,ca.state,ca.radix,ca.mode,ca.owner.trans (asWord _),
          ca.src,ca.len,ca.dst,ca.base.trans (ownerBase g),ca.side,x.trans addr⟩
      have key : a.getReg .x8 = MenuMiss.w k := y.trans (MenuMiss.byte _)
      have bt := (write_stable v hi w).bounds v b
      obtain ⟨u,n,limit,run,done,ok,keep⟩ := MenuMiss.fillPrefix r pa key
        (bt.nonce k hk) bt.degree (frozenWrite v hi w frozen) act (sa.cache cache)
        (by rw [← addr,flag,cold])
      obtain ⟨side,reg⟩ := returned ca done
      exact ⟨u,n,limit,run,done.pc,side,done.precise,reg,ok,keep,by rw [addr,done.flag]; decide⟩
    next hot =>
      exact ⟨a,0,by decide,.refl,pa,ca,fun _ _ => rfl,⟨rfl,rfl⟩,sa.cache cache,
        fun _ _ _ _ _ => rfl,fun z => hot (flag.symm.trans z)⟩
  obtain ⟨u,n,limit,run,pu,cu,f,xu,ok,keep,live⟩ := route
  obtain ⟨t,et,pt,ct,m,xt⟩ := Cached.next_walk pu cu hi
  have post := SignerLog.Scan.TargetStages.Issue.Menu.Front.nextSide.run q et
    (by rw [pu]; decide) (by rw [pu]; decide)
  have st := Silent.same m
  refine ⟨t,12+n+4,by omega,(pre.trans run).trans post,⟨pt,ct,⟨a,w,?_⟩,xt.trans (xu.trans xa)⟩,
    st.cache ok,(sa.keep.trans keep).trans st.keep,fun z => live ((congrFun m _).symm.trans z)⟩
  intro z hz
  exact (congrFun m z).trans (f z hz)
end

end Alias29.U2752.Signer.Scan.Stores.Menu.Physical

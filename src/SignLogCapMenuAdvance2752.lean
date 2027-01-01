import SignLogCapMenuSides2752
import SignLogCapMenuFill2752

/-! See docs/reduction/SignLogCapChildMenu2752.md, "Cache and packet". -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid Ports ptr)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogHeads.Bucket.Site.ChildInsert (Frozen Silent Retained CacheOK half_slot)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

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

#print axioms advance
end Alias29.U2752.Signer.Scan.Stores.Menu.Physical

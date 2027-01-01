import SignLogCapMenuAdvance2752
import SignLogCapWalkFill2752

/-! Charge the advance window of SignLogCapMenuAdvance2752.
See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid Ports ptr)
open LogCap.OwnerWalk (Leg)
open LogHeads.Bucket.Site.ChildInsert (Frozen Silent Retained CacheOK half_slot)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {s t u entry : MachineState} {g : Args} {i : Nat} {q : Hash}

theorem advancePrice (pc : s.pc = 0x6e00) (v : Valid g) (b : Bounds g s) (hi : i < 2)
    (c : Cached.Side g i s) (frozen : Frozen entry s) (act : g.owner.toNat < 2^(entry.getMem 4376).toNat) (cache : CacheOK q entry s) :
    ∃ t, Leg q s t 24 874 ∧ Advanced g i s t ∧
      CacheOK q entry t ∧ Retained s t ∧ t.getMem (ptr g s i + 56) ≠ 0 := by
  obtain ⟨a,ea,pa,ca,w,x,y,xa⟩ := Cached.side_walk pc v c hi
  have pre := SignerLog.Scan.TargetStages.Issue.Menu.Front.side.charge q ea
    (by rw [pc]; decide) (by rw [pc]; decide)
  have sa := silent v hi w
  let k := (s.getByte (g.table i)).toNat
  have hk : k < 25 := b.half_index i hi
  have addr : ptr g s i = MenuMiss.half g.owner.toNat i k := selected v hi s
  have slot := half_slot v.owner hi hk
  have flag : a.getMem (ptr g s i+56) = s.getMem (ptr g s i+56) := by
    rw [addr]; exact sa.flags _ slot
  have route : ∃ u, Leg q a u 24 855 ∧ u.pc = 0x6f50 ∧
      Cached.Side g i u ∧ MenuMiss.FrameAt g.owner.toNat i a u ∧ Cached.WalkRegs a u ∧
      CacheOK q entry u ∧ Retained a u ∧ u.getMem (ptr g s i + 56) ≠ 0 := by
    split at pa
    next cold =>
      have r : MenuMiss.Input g.owner.toNat i k a :=
        ⟨v.owner,hi,hk,ca.state,ca.radix,ca.mode,ca.owner.trans (asWord _),
          ca.src,ca.len,ca.dst,ca.base.trans (ownerBase g),ca.side,x.trans addr⟩
      have key : a.getReg .x8 = MenuMiss.w k := y.trans (MenuMiss.byte _)
      have bt := (write_stable v hi w).bounds v b
      obtain ⟨u,run,done,ok,keep⟩ := MenuMiss.fillPrice r pa key
        (bt.nonce k hk) bt.degree (frozenWrite v hi w frozen) act (sa.cache cache)
        (by rw [← addr,flag,cold])
      obtain ⟨side,reg⟩ := returned ca done
      exact ⟨u,run,done.pc,side,done.precise,reg,ok,keep,by rw [addr,done.flag]; decide⟩
    next hot =>
      exact ⟨a,(Leg.refl q a).weaken (by decide) (by decide),pa,ca,fun _ _ => rfl,⟨rfl,rfl⟩,sa.cache cache,
        fun _ _ _ _ _ => rfl,fun z => hot (flag.symm.trans z)⟩
  obtain ⟨u,run,pu,cu,f,xu,ok,keep,live⟩ := route
  obtain ⟨t,et,pt,ct,m,xt⟩ := Cached.next_walk pu cu hi
  have post := SignerLog.Scan.TargetStages.Issue.Menu.Front.nextSide.charge q et
    (by rw [pu]; decide) (by rw [pu]; decide)
  have st := Silent.same m
  refine ⟨t,(pre.trans run).trans post,⟨pt,ct,⟨a,w,?_⟩,xt.trans (xu.trans xa)⟩,
    st.cache ok,(sa.keep.trans keep).trans st.keep,fun z => live ((congrFun m _).symm.trans z)⟩
  intro z hz
  exact (congrFun m z).trans (f z hz)

#print axioms advancePrice
end Alias29.U2752.Signer.Scan.Stores.Menu.Physical

import SignLogCapMenuBack2752
import SignLogCapWalkMenu2752
import SignLogCapMenuComplete2752

namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OwnerTip Scan.Stores
open LogCap.OwnerWalk (Leg)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen Silent Retained)
open Menu.Physical (Halves)
variable {s t u v entry : MachineState} {p : Word} {f a n : Nat} {q : Hash}

theorem frontPrice (e : Entry s p f a n) (frozen : Frozen entry s) (cache : CacheOK q entry s) :
    ∃ u v, Leg q s v 49 1829 ∧
      u.pc = 0x6f60 ∧ u.getMem 4320 = entry.getMem 4320 ∧
      Halves q entry s u (args s f a n) ∧ Back q s u v p f a n ∧
      CacheOK q entry v ∧ Retained s v ∧ Silent u v := by
  obtain ⟨t, first, c⟩ := OwnerTip.prepare e.site.code_at e.pc e.toReady
  have arg : Cached.args t = args s f a n := by
    rw [Cached.args, c.dst, c.owner, c.offset]
    rfl
  have valid : Cached.Valid (Cached.args t) := arg.symm ▸ e.valid
  have ports : Cached.Ports t := ⟨(c.keep _ (by decide)).trans e.ports.state,
    (c.keep _ (by decide)).trans e.ports.mode,(c.keep _ (by decide)).trans e.ports.src,
    (c.keep _ (by decide)).trans e.ports.len,(c.keep _ (by decide)).trans e.ports.dst⟩
  have table : Menu.Table t := e.table.keep (fun z _ => congrFun c.mem z)
  have deg (j : Nat) (hj : j < 2) : MenuMiss.degree t j ≤ 7 := by
    rw [MenuMiss.degree,MachineState.getMem,c.mem]
    exact e.degree j hj
  have fz : Frozen entry t := fun z hz => (congrFun c.mem z).trans (frozen z hz)
  have st := Silent.same c.mem
  obtain ⟨u,v,run,pc,position,halves,out,root,divisor,ok,keep,silent⟩ :=
    Menu.Physical.runPrice c.pc ports valid (table.bounds valid deg) fz (st.cache cache)
  obtain ⟨back,saved,link⟩ := savedPrefix c out e
  rw [arg] at halves out root
  have ptr (j : Nat) : Cached.ptr (args s f a n) t j = Cached.ptr (args s f a n) s j := by
    rw [Cached.ptr,Cached.ptr,MachineState.getByte,MachineState.getByte,
      MachineState.getMem,MachineState.getMem,c.mem]
  have stub : SignerLog.Scan.TargetStages.Issue.Menu.Checked p.toNat 7 := by
    have site := e.site
    rcases site with rfl | rfl | rfl <;>
      unfold SignerLog.Scan.TargetStages.Issue.Menu.Checked <;> decide +kernel
  have pre := stub.charge q first (by rw [e.pc]) (by rw [e.pc])
  have left := out.left
  have right := out.right
  rw [ptr] at left right
  rw [Menu.rootRequest,ptr,ptr] at root
  refine ⟨u,v,pre.trans run,pc,position,?_,
    ⟨back,out.ports,saved,link,divisor.trans (c.keep _ (by decide)),
      out.x26.trans (c.keep _ (by decide)),root,left,right,
      out.position.trans (congrFun c.mem _),samePrefix e c out⟩,ok,st.keep.trans keep,silent⟩
  intro i hi
  have cert := halves i hi
  rw [ptr,Menu.Physical.choice,MachineState.getByte,MachineState.getMem,c.mem] at cert
  exact cert
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OwnerTip Scan.Stores WordMem
open LogCap.OwnerWalk (Leg)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen Silent Retained)
open Menu.Physical (Halves)
variable {s t u v entry : MachineState} {p : Word} {f a n : Nat} {q : Hash}

theorem menuPrice (e : Entry s p f a n) (frozen : Frozen entry s) (cache : CacheOK q entry s) :
    ∃ u t, Leg q s t 49 (7*n+1838) ∧ u.pc = 0x6f60 ∧
      u.getMem 4320 = entry.getMem 4320 ∧ Halves q entry s u (args s f a n) ∧
      Result q s u t p f a n ∧ CacheOK q entry t ∧ Retained s t ∧ Silent u t := by
  obtain ⟨u,v,pre,pc,pos,halves,back,ok,keep,postMenu⟩ := frontPrice e frozen cache
  obtain ⟨t,post,done⟩ := Installed.finishUnit q e.site e.site.code_at back.toReturned
  have silent := tipSilent e back done
  have cost : OwnerTip.cost v a n ≤ 7*n+9 := cost_bound
  have paid := pre.trans (Leg.steps q post.steps)
  exact ⟨u,t,paid.weaken le_rfl (by omega),pc,pos,halves,resultPrefix e back done,
    silent.cache ok,keep.trans silent.keep,postMenu.trans silent⟩
end

end Alias29.U2752.Signer.OwnerMenu

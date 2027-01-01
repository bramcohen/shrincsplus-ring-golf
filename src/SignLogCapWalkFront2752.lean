import SignLogCapMenuBack2752
import SignLogCapWalkMenu2752

/-! Charge the back window of SignLogCapMenuBack2752.
See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OwnerTip Scan.Stores
open LogCap.OwnerWalk (Leg)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen Silent Retained)
open Menu.Physical (Halves)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

variable {s t u v entry : MachineState} {p : Word} {f a n : Nat} {q : Hash}

private theorem savedPrice (call : Calling s t p f a n) (out : Menu.Returned (Cached.args t) t v)
    (e : Entry s p f a n) :
    OwnerTip.Returned v p f a n ∧ Saved s v ∧ v.getReg .x1 = p+28 := by
  have regs := out.registers
  simp only [Cached.regs, Prod.mk.injEq] at regs
  obtain ⟨h1,h3,h4,h6,h7,h8,h9,h28,h29,h30,h31⟩ := regs
  refine ⟨call.returned e.toReady out.pc e.site.even h4 h8 h9,?_,h1.trans call.link⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact Eq.trans (by assumption) (call.keep _ (by decide))

private theorem samePrice (e : Entry s p f a n) (call : Calling s t p f a n)
    (out : Menu.Returned (args s f a n) t v) (z : Word) (away : Outside s f z)
    (other : z.toNat < a+32*n ∨ a+32*n+24 ≤ z.toNat) : v.getMem z = s.getMem z := by
  have own := e.owner
  have hi := e.room
  have ja : (args s f a n).dest.toNat = a+32*n := small (by omega)
  refine (out.frame z away.1 ?_ ⟨?_,?_⟩ ?_).trans (congrFun call.mem z)
  · dsimp only [args]
    rw [small (by omega)]
    exact away.2
  · rintro rfl; omega
  · rintro rfl
    rw [e.valid.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl] at other
    omega
  · rintro rfl
    rw [e.valid.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at other
    omega


theorem frontPrice (e : Entry s p f a n) (frozen : Frozen entry s) (act : (args s f a n).owner.toNat < 2^(entry.getMem 4376).toNat) (cache : CacheOK q entry s) :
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
    Menu.Physical.runPrice c.pc ports valid (table.bounds valid deg) fz (by rw [arg]; exact act) (st.cache cache)
  obtain ⟨back,saved,link⟩ := savedPrice c out e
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
      out.position.trans (congrFun c.mem _),samePrice e c out⟩,ok,st.keep.trans keep,silent⟩
  intro i hi
  have cert := halves i hi
  rw [ptr,Menu.Physical.choice,MachineState.getByte,MachineState.getMem,c.mem] at cert
  exact cert

#print axioms frontPrice
end Alias29.U2752.Signer.OwnerMenu

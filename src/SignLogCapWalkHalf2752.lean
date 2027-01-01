import SignLogCapMenuHalf2752
import SignLogCapWalkWindow2752
import SignLogCapWalkDegree2752

/-! Charge the half window of SignLogCapMenuHalf2752.
See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.Signer.MenuMiss
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
open LogCap.OwnerWalk (Leg)
open LogHeads.Bucket.Site.ChildInsert (Key CacheOK Frozen Silent Retained quarterValue)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {s t entry : MachineState} {o i k j n : Nat} {q : Hash} {hdr x y : Word}

theorem halfPrice (r : Live o i k (header entry) s) (hp : s.pc = pc 61)
    (hd : degree entry 0 ≤ 7) (frozen : Frozen entry s) (act : o < 2^(entry.getMem 4376).toNat) (cache : CacheOK q entry s)
    (cold : s.getMem (half o i k+56) = 0)
    (points : Points o i k s (left entry o i k) (right entry o i k))
    (live : ∀ e : Fin 2, nonce entry k e < 5 ∧
      s.getMem (quarter o i e (nonce entry k e)+56) ≠ 0) :
    ∃ t, Leg q s t 8 270 ∧ t.pc = 0x6f50 ∧ Hold o i s t ∧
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
  have pre := SignerLog.Scan.TargetStages.Issue.Menu.Front.halfCall.charge q a
    (by rw [hp]; decide) (by rw [hp]; decide)
  refine ⟨t,pre.trans (MenuChain.charge_run q ready run),out.pc.trans ret,hold.trans h,?_,out.flag,ok,silent.keep.trans keep⟩
  have l : t.getMem (links o i k) = s.getMem (links o i k) := out.links.trans (congrFun mem _)
  rw [Points,l]
  exact points

#print axioms halfPrice
end Alias29.U2752.Signer.MenuMiss

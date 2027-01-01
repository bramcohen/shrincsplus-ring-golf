import SignLogCapMenuLinks2752
import SignLogCapWalkRoot2752
import SignLogCapWalkLinks2752

/-! Charge the links window of SignLogCapMenuLinks2752.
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

theorem runPrice (pc : s.pc = 0x6da8) (p : Ports s) (v : Valid (Cached.args s))
    (bounds : Bounds (Cached.args s) s) (frozen : Frozen entry s) (act : (Cached.args s).owner.toNat < 2^(entry.getMem 4376).toNat) (cache : CacheOK q entry s) :
    ∃ u t, Leg q s t 49 1822 ∧
      u.pc = 0x6f60 ∧ u.getMem 4320 = entry.getMem 4320 ∧ Halves q entry s u (Cached.args s) ∧
      Returned (Cached.args s) s t ∧ Cached.Root (Cached.args s) (q (rootRequest (Cached.args s) s u)) t ∧
      t.getReg .x27 = s.getReg .x27 ∧ CacheOK q entry t ∧ Retained s t ∧ Silent u t := by
  obtain ⟨u,pre,ready,ok,keep,halves⟩ := linkedPrice pc p v bounds frozen act cache
  obtain ⟨t,post,out,root,divisor,mem⟩ := ready.finish v q
  have st := Silent.outside mem
  exact ⟨u,t,pre.trans (ready.charge v post),ready.pc,(ready.position v).trans
    (frozen _ (.inl (by decide))),halves,out,root,divisor,st.cache ok,keep.trans st.keep,st⟩

#print axioms runPrice
end Alias29.U2752.Signer.Scan.Stores.Menu.Physical

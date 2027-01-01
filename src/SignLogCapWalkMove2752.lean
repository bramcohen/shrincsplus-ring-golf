import SignLogCapWalkStore2752
import SignLogCapChildSeekTip2752

/-! Keep the occupied links at cursor writes and read-only transitions.
See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout)
open LogHeads.Bucket.Site (ChildReady Fixed fixedAddr)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen frameSilent readyStep)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {h : Height} {s t entry : MachineState} {c : Nat → Nat} {j : Nat} {q : Hash}

theorem Store.cursor (a : Store h s c) (lo : 2 ≤ j) (hi : j < 2*h.count)
    (mem : ∀ z, z ≠ framePtr j+24 → t.getMem z = s.getMem z) :
    Store h t c ∧ LogHeads.Bucket.Site.Fixed s t := by
  have size := (Heap.width h).2
  have small : j < 128 := by omega
  have fixed : LogHeads.Bucket.Site.Fixed s t := by
    intro z hz
    apply mem
    intro eq
    have addr := Lazy.frame_nat small
    have off : (24 : Word).toNat = 24 := rfl
    unfold fixedAddr at hz
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at hz
    omega
  have frame := fixed.framePool ((childLayout h).used_pool c)
  exact ⟨⟨a.placed.cursor lo hi mem,a.fields.move small (fun z _ _ _ ne => mem z ne),
    a.slots.move (frameSilent frame).keep (fun _ x hx => frame.pair x hx.used)
      (fixed 4376 (by unfold fixedAddr; decide))⟩,fixed⟩

theorem Store.kept (a : Store h s c) (same : TopSeek.Kept s t)
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK q entry s) :
    Store h t c ∧ ChildReady t ∧ Frozen entry t ∧ CacheOK q entry t := by
  have size : 2 < 2*h.count := by cases h <;> decide
  obtain ⟨next,fixed⟩ := a.cursor (t := t) (by decide : 2 ≤ 2) size (fun z _ => congrFun same.mem z)
  refine ⟨next,readyStep ready ?_ (fun z _ => congrFun same.mem z),
    fun z hz => (congrFun same.mem z).trans (fr z hz),
    (frameSilent (fixed.framePool ((childLayout h).used_pool c))).cache cache⟩
  exact fun r hr => same.regs _ (fun bad => hr (List.mem_cons_of_mem _ bad))

#print axioms Store.cursor
#print axioms Store.kept
end Alias29.U2752.LogCap.OwnerWalk

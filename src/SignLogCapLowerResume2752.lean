import SignLogCapLowerSuffix2752
import SignLogCapLowerSpatial2752
import SignRouteOfferStep

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again parent)
open Signer.Scan.Stores.UpperOffer (Snapshot Outside)
open Signer.Scan.Stores.UpperOffer.Callback (Away Unchanged)
open LowerFrames (count)
open LogHeads.Append (Bank pointer)
open LogHeads.Scan (Held saved cur)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {h : Hash} {l : Layer} {s t : MachineState} {j n : ℕ}
    {p d : Word} {xs : List Word} {head ends : Fin 128 → Word}
    {ps : Fin 128 → List Word}

theorem after_pointer (go : Again h l s t) (hi : 0xc0000 ≤ p.toNat) :
    pointer t p = pointer s p := by
  have high : 0xc0000 ≤ (alignToDword p).toNat := by
    rw [alignToDword_toNat]
    omega
  have e := go.done.frame (alignToDword p) (by
    unfold Away Outside Unchanged
    refine ⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega),?_⟩
    intro eq
    rw [eq] at high
    exact absurd high (by decide)) (by
      intro eq
      rw [eq] at high
      exact absurd high (by decide))
  rw [pointer,pointer,WordMem.getWord32_eq,WordMem.getWord32_eq,e]

theorem after_link (go : Again h l s t) (hi : j < count l)
    (len : n ≤ capacity l j) (a : live l j n p) :
    pointer t (p+28) = pointer s (p+28) := by
  have ok := room_live hi len a
  apply after_pointer go
  rw [ok.link hi]
  exact (ok.bounds hi).1.trans (Nat.le_add_right ..)

theorem after_bank (go : Again h l s t) (hi : j < count l)
    (len : n ≤ capacity l j) (high : ∀ i, 0xc0000 ≤ (head i).toNat)
    (a : Bank s head (live l j n) ps ends) :
    Bank t head (live l j n) ps ends :=
  a.frame (fun i => after_pointer go (high i)) (fun _ => after_link go hi len)

theorem after_cursor (go : Again h l s t) (root : s.getReg .x4 = 0x92040) :
    saved t = saved s := by
  have frame : t.getReg .x4 = s.getReg .x4 := congrArg Snapshot.node go.done.snapshot
  have e := go.done.frame (alignToDword (0x92040 + 28)) (by
    unfold Away Outside Unchanged
    decide) (by decide)
  unfold saved cur pointer
  rw [frame,root,WordMem.getWord32_eq,WordMem.getWord32_eq,e]

theorem after_suffix (go : Again h l s t) (root : s.getReg .x4 = 0x92040)
    (hi : j < count l) (len : n ≤ capacity l j)
    (a : Held s (live l j n) xs d) : Held t (live l j n) xs d :=
  a.frame (after_cursor go root) (fun _ => after_link go hi len)

theorem after_seek (go : Again h l s t) (pass : s.getReg .x7 = 0) :
    t.pc = (parent l).seek ∧ t.getReg .x7 = 0 :=
  ⟨go.next.pc.trans (if_pos pass), (congrArg Snapshot.pass go.done.snapshot).trans pass⟩

#print axioms after_bank
#print axioms after_suffix
#print axioms after_seek
end Alias29.U2752.LogHeap.Meter

import SignLogCapLowerOffsets2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count cut addr)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open LowerFrames (leaf_index)
open LowerFrames (base addr_nat count_le)
variable {l : Layer} {s t : MachineState} {a b : Account} {i j : Nat} {x : Word}

def FixedOffset (x : Word) := x = 0 ∨ x = 8 ∨ x = 16 ∨ x = 40

theorem FixedOffset.bound (h : FixedOffset x) : x.toNat < 64 := by
  rcases h with rfl|rfl|rfl|rfl <;> decide

theorem FixedOffset.safe (h : FixedOffset x) (hi : i < count l) :
    Untouched (addr i + x) := by
  have high := hi.trans_le (count_le l)
  have small := h.bound
  unfold Untouched OffArena
  rw [offset_num hi small,base]
  omega

theorem Frames.move (fs : Frames l a s) (same : b.len = a.len)
    (keep : ∀ j, 1 ≤ j → j < count l → ∀ x, FixedOffset x →
      t.getMem (addr j+x) = s.getMem (addr j+x)) : Frames l b t := by
  refine ⟨?_,by rw [same,fs.root]⟩
  intro j lo hi
  rw [same]
  have h := keep j lo hi 0#64 (.inl rfl)
  rw [BitVec.add_zero] at h
  exact (fs.read j lo hi).move (fun x hx => keep j lo hi x (.inr hx)) h

theorem Frames.cursor (fs : Frames l a s) (same : b.len = a.len)
    (hi : i < count l)
    (keep : ∀ z, z ≠ addr i + 24 → t.getMem z = s.getMem z) : Frames l b t := by
  apply fs.move same
  intro j _ hj x hx
  apply keep
  intro eq
  have bad := (offset_eq hj hi hx.bound (by decide : (24 : Word).toNat < 64) eq).2
  rw [bad] at hx
  exact absurd hx (by unfold FixedOffset; decide)

theorem Frames.changed (fs : Frames l a s) (same : b.len = a.len)
    (hi : i < count l) (ptr : s.getReg .x4 = addr i) (chg : TopSeek.Deep.Changed s t x) :
    Frames l b t := by
  apply fs.cursor same hi
  intro z ne
  exact chg.keep z (by rw [TopSeek.stateAddr,ptr]; exact ne)

theorem Frames.root_step (fs : Frames l a s) (e : ExceptRoot s t) : Frames l a t :=
  fs.cursor rfl (show 1 < count l by cases l <;> decide) e

#print axioms Frames.move
#print axioms Frames.changed
#print axioms Frames.root_step
end Alias29.U2752.LogHeap.Meter

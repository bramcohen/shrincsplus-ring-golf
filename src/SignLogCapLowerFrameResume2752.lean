import SignLogCapLowerFrameMove2752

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

open Signer.Scan.Attached.Route.LowerCall (Again)
open Signer.Scan.Stores.UpperOffer (Outside)
open Signer.Scan.Stores.UpperOffer.Callback (Away Unchanged)
variable {h : Hash}

theorem again_frame (go : Again h l s t) (hi : j < count l) (small : x.toNat < 64) :
    t.getMem (addr j+x) = s.getMem (addr j+x) := by
  have high := hi.trans_le (count_le l)
  have bound : 0x92000 ≤ (addr j+x).toNat ∧ (addr j+x).toNat < 0xb1000 := by
    rw [offset_num hi small,base]
    omega
  apply go.done.frame
  · unfold Away Outside Unchanged
    refine ⟨.inl (by omega),.inr (by omega),.inr (by omega),?_⟩
    intro e
    rw [e] at bound
    exact absurd bound.1 (by decide)
  · intro e
    rw [e] at bound
    exact absurd bound.1 (by decide)

theorem Frames.resume (fs : Frames l a s) (go : Again h l s t) : Frames l a t :=
  fs.move rfl (fun _ _ hi _ hx => again_frame go hi hx.bound)

#print axioms again_frame
#print axioms Frames.resume
end Alias29.U2752.LogHeap.Meter

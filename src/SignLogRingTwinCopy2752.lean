import SignLogRingCoverage2752
import SignLogOwnerCopied2752

/-! Transfer the paired rows to the three record families at menu clear.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open LogCharge (source)
open Attached.Route (CopyFields)
variable {h : Hash} {x y : MachineState}

structure Copied (d : ℕ) (s t u v : MachineState) : Prop where
  left : CopyFields u s
  right : CopyFields v t
  guard : ∀ k, Row2.Lane k → Agree s t (8192+k)
  sibling : ∀ i, i < 44 → ∀ k, Row2.Lane k → Agree s t (Row2.src 8288 i+k)
  label : ∀ i, i < 8*2^d → ∀ k, Row2.Lane k → Agree u v (Row2.dst .labels i+k)

theorem offset {k : Word} (p : Word) (lane : Row2.Lane k) : Lane p (p+k) := by
  rcases lane with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
theorem slot_source (i : ℕ) : Row2.src 8288 i = slot (i+2) := by
  rw [Row2.src,slot,show 8288+32*i = 8224+32*(i+2) by omega]
  rfl

theorem label_source (r : Start d 1 s) (i : ℕ) :
    Row2.src (s.getReg .x19).toNat i = source (w (buffer 2)) i := by
  rw [r.src,Row2.src,source,w_shl,w_add]
  change w (buffer 2 + 32*i) = _
  rw [show i*2^5 = 32*i by omega]

theorem label_width (hd : d ≤ 6) : width d 2 = 8*2^d := by
  have bound := Nat.pow_le_pow_right (n := 2) (by decide) hd
  rw [width,show d+2+1 = d+3 by omega,pow_add]
  omega

theorem Descended.copied (rows : Descended h d 44 s t u v) (ok : InRange d s)
    (l : Row2.Output u x d) (r : Row2.Output v y d) :
    Copied d u v x y := by
  refine ⟨⟨l.field,l.sibling⟩,⟨r.field,r.sibling⟩,?_,?_,?_⟩
  · intro k lane
    exact rows.hit 45 (by decide) (by decide) _ (ok.last (offset _ lane))
  · intro i hi k lane
    rw [slot_source]
    exact rows.hit (i+2) (by omega) (by omega) _ (ok.path (by omega) (by omega) (offset _ lane))
  · intro i hi k lane
    unfold Agree
    rw [r.label i hi k lane,l.label i hi k lane,label_source rows.r,label_source rows.l]
    exact rows.data i (by rw [label_width rows.l.hi];exact hi) _ (offset _ lane)

#print axioms offset
#print axioms slot_source
#print axioms label_source
#print axioms label_width
#print axioms Descended.copied
end Alias29.U2752.Signer.Scan.RingRows.Twin

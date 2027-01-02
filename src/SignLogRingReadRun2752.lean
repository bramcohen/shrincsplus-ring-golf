import SignLogRingReadBoundary2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace RowRead
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Accepted)
open Verifier.Unary (Node)
open Verifier.Descriptors (profileIndex)
variable {A : Accepted} {h : Hash} {sig : Wire.Sig2752 (profileIndex A)}

open RingRows (Frame Safe addr degree width w)
open RingRows.LogCharge (siblingTag guardTag Tags)
open RingRows.Twin (initial atWord cell labelAt closeAt closePlain Computed
  target capRad RowWay PrefixCells RowInput DescentLog parentAt labelPair)
variable {s t u v : MachineState} {d j k : ℕ}

theorem layer (row : RowWay h (Forward.depth A) j s t)
    (input : RowInput (Forward.depth A) j s) (p : Params A s) (hi : j ≤ 45) :
    LayerAt h A j s t ∧ RowInput (Forward.depth A) (j-1) t := by
  obtain ⟨u,v,first,tags,last,run,bounds⟩ := row.turn
  have pad : u.getMem 4112 = 0 := (congrFun first 4112).trans p.pad
  have cells := run.cells (RingRows.width_max _ _) hi (p.small hi) pad (input.setup tags)
  exact ⟨endLayer p hi first tags last cells,
    input.ok.move row.frame,input.last.move row.frame,fun _ => (bounds input).radix⟩

/-- Pull the saved marks back to where the signer writes them. Carry
the descent equation forward over the same sequence of rows. -/
theorem run (path : DescentLog h (Forward.depth A) k s t) (hi : k ≤ 44)
    (p : Params A s) (input : RowInput (Forward.depth A) (k+1) s)
    (final : Surface A sig 1 t) :
    Surface A sig (k+1) s ∧
    (Before h A sig (k+1) (labelAt s (k+2)) → Before h A sig 1 (labelAt t 2)) := by
  induction path with
  | done => exact ⟨final,fun r => r⟩
  | @step k s u t row rest ih =>
    obtain ⟨data,next⟩ := layer row input p (by omega)
    obtain ⟨mid,carry⟩ := ih (by omega) (p.move row.frame) next final
    exact ⟨data.surface mid,fun reach => carry (data.advance (by omega) (by omega) mid reach)⟩

theorem replay (path : DescentLog h (Forward.depth A) 44 s t)
    (p : Params A s) (input : RowInput (Forward.depth A) 45 s) (final : Surface A sig 1 t) :
    Before h A sig 1 (labelAt t 2) :=
  (run path le_rfl p input final).2 (fun lt => (Nat.lt_irrefl 45 lt).elim)

#print axioms layer
#print axioms run
#print axioms replay
end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

import ReaderInstalledLanding2752

/-! See docs/reduction/ReaderInstalledProducer2752.md §25. -/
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

open RingRows.Twin (atWord cell ForwardDescentLog RowInput)
variable {V : Nodes} {lo hi : BitVec 64} {k : ℕ} {s t : MachineState}

structure Reached (A : Accepted) (V : Nodes) (k : ℕ) (s : MachineState) : Prop where
  buffer : k < 44 → BufferAt A V (k+2) s
  marks : ∀ j, k+1 < j → j ≤ 45 →
    atWord s (cell (j+1)) = V j (other A j) (Forward.value A j)
  guard : k < 44 → atWord s (cell 0) = V 45 (active A 45) (Forward.value A 46+13)

theorem Equations.advanceLog (eq : Equations h A lo hi V)
    (path : ForwardDescentLog h (Forward.depth A) k s t) (bound : k ≤ 44)
    (p : Params A s) (input : RowInput (Forward.depth A) (k+1) s)
    (left : s.getMem 16 = lo) (right : s.getMem 24 = hi)
    (old : Reached A V k s) : Reached A V 0 t := by
  induction path with
  | done => exact old
  | @step k s u t row rest ih =>
    obtain ⟨data,frame,next⟩ := eq.layer (by omega) (by omega) row input p left right
      (fun lt => old.buffer (by omega))
    refine ih (by omega) (p.move row.frame) next
      ((row.frame 16 (by decide)).trans left) ((row.frame 24 (by decide)).trans right) ?_
    constructor
    · exact fun _ => data.buffer
    · intro j low high
      by_cases same : j = k+2
      · subst j
        exact data.mate
      · exact (frame.upper j (by omega) high).trans (old.marks j (by omega) high)
    · intro _
      by_cases top : k+2 = 45
      · exact data.guard top
      · exact (frame.first (by omega)).trans (old.guard (by omega))

theorem Equations.reached (eq : Equations h A lo hi V)
    (path : ForwardDescentLog h (Forward.depth A) 44 s t)
    (p : Params A s) (input : RowInput (Forward.depth A) 45 s)
    (left : s.getMem 16 = lo) (right : s.getMem 24 = hi) : Reached A V 0 t := by
  apply eq.advanceLog path le_rfl p input left right
  constructor
  · intro bad
    omega
  · intro j low high
    omega
  · intro bad
    omega

#print axioms Equations.advanceLog
#print axioms Equations.reached
end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

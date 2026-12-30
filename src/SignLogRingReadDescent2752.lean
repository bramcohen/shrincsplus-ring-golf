import SignLogRingReadRoute2752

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

/-- After completing the active column, the opposite mark suffices to
identify both children. No condition on either shallow mark is needed. -/
def Cut (h : Hash) (A : Accepted) (sig : Wire.Sig2752 (profileIndex A))
    (j : ℕ) (v : ℕ → Node) : Prop :=
  RingWalk.labels A sig h =
    RingWalk.descend h A (RingWalk.fields A sig) j (v (active A j))

def Mate (h : Hash) (A : Accepted) (sig : Wire.Sig2752 (profileIndex A))
    (j : ℕ) (v : ℕ → Node) : Prop :=
  let D := RingWalk.fields A sig
  Unary.ordinary h D.header (RingWalk.otherBase A j) (Forward.value A j) (D.mark j) =
    v (other A j)

variable {j : ℕ} {v u : ℕ → Node}

theorem Mate.ordered (mate : Mate h A sig j v) :
    RingWalk.ordered h A (RingWalk.fields A sig) j (v (active A j)) = children A j v := by
  dsimp only [Mate] at mate
  rw [RingWalk.ordered,childOrder]
  dsimp only
  rw [mate]

theorem top (guard : Unpack.guardResult A sig.guard.val h = v (active A 45)) :
    Cut h A sig 45 v := by
  unfold Cut RingWalk.labels
  rw [guard]

theorem Cut.step (cut : Cut h A sig (j+1) v) (mate : Mate h A sig (j+1) v)
    (parent : RingWalk.parent h A (RingWalk.fields A sig) j (children A (j+1) v) =
      u (active A j)) : Cut h A sig j u := by
  unfold Cut at cut ⊢
  rw [cut,RingWalk.descend,mate.ordered,parent]

def Before (h : Hash) (A : Accepted) (sig : Wire.Sig2752 (profileIndex A))
    (j : ℕ) (v : ℕ → Node) : Prop :=
  j < 45 → RingWalk.labels A sig h = RingWalk.descend h A (RingWalk.fields A sig) j
    (RingWalk.parent h A (RingWalk.fields A sig) j (children A (j+1) v))

theorem Cut.before (cut : Cut h A sig (j+1) v) (mate : Mate h A sig (j+1) v) :
    Before h A sig j v := by
  intro _
  unfold Cut at cut
  rw [cut,RingWalk.descend,mate.ordered]

#print axioms Mate.ordered
#print axioms top
#print axioms Cut.step
#print axioms Cut.before
end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

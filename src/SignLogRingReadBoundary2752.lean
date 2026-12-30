import SignLogRingReadLayer2752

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

structure Surface (A : Accepted) (sig : Wire.Sig2752 (profileIndex A)) (j : ℕ)
    (s : MachineState) : Prop where
  guard : j < 45 → Unpack.node sig.guard.val = atWord s (cell 0)
  marks : ∀ m, j < m → m ≤ 45 → (RingWalk.fields A sig).mark m = atWord s (cell (m+1))

theorem stamp (j i n : ℕ) :
    Forward.address j i n = initial i j + 256*n := by
  unfold Forward.address initial
  omega

theorem activeBase (A : Accepted) (j : ℕ) :
    RingWalk.ownBase A j = w (initial (active A j) j) := by
  rw [RingWalk.ownBase,stamp] <;> rfl

theorem peerBase (A : Accepted) (j : ℕ) :
    RingWalk.otherBase A j = w (initial (other A j) j) := by
  rw [RingWalk.otherBase,stamp] <;> rfl

theorem LayerAt.parent (row : LayerAt h A j s t) (sig : Wire.Sig2752 (profileIndex A))
    (lo : 2 ≤ j) (lt : j < 45) :
    RingWalk.parent h A (RingWalk.fields A sig) j (children A (j+1) (labelAt s (j+1))) =
      labelAt t j (active A j) := by
  have serial : RingWalk.serial A (RingWalk.fields A sig) j =
      w (initial (active A j) j + 256*Forward.rowCap j) := by
    simp only [RingWalk.serial,if_neg (show j ≠ 1 by omega),activeBase,Unary.tag]
    exact RingRows.w_add _ _
  rw [RingWalk.parent,RingWalk.request,serial,activeBase]
  exact row.pair lt

theorem guardResult (A : Accepted) (h : Hash) (sig : Wire.Sig2752 (profileIndex A)) :
    Unpack.guardResult A sig.guard.val h =
      closeAt h (Unpack.tag A) (w (initial (active A 45) 45))
        (if Forward.value A 46 = 22 then 135 else 131) (Forward.value A 46+13)
        (Unpack.node sig.guard.val) := by
  have lane (n : ℕ) : Unpack.lane A n = Unary.tag (w (initial (active A 45) 45)) n := by
    rw [Unpack.lane,stamp]
    exact (RingRows.w_add _ _).symm
  have base : Unpack.lane A 0 = w (initial (active A 45) 45) := activeBase A 45
  rw [Unpack.guardResult,Unpack.initialQuery,base,lane (Forward.value A 46+12)] <;> rfl

theorem LayerAt.surface (row : LayerAt h A (j+1) s t) (p : Surface A sig j t) :
    Surface A sig (j+1) s := by
  constructor
  · intro lt
    exact (p.guard (by omega)).trans (row.first lt)
  · intro m lo hi
    exact (p.marks m (by omega) hi).trans (row.upper m lo hi)

theorem LayerAt.advance (row : LayerAt h A (j+1) s t) (lo : 1 ≤ j) (hi : j+1 ≤ 45)
    (p : Surface A sig j t) (beginAt : Before h A sig (j+1) (labelAt s (j+2))) :
    Before h A sig j (labelAt t (j+1)) := by
  have mate : Mate h A sig (j+1) (labelAt t (j+1)) := by
    dsimp only [Mate]
    rw [p.marks _ (by omega) hi,peerBase]
    exact row.sibling
  have cut : Cut h A sig (j+1) (labelAt t (j+1)) := by
    rcases eq_or_lt_of_le hi with e|lt
    · have eq : j = 44 := by omega
      subst j
      apply top
      rw [guardResult,p.guard (by decide)]
      exact row.guard rfl
    · unfold Cut
      rw [beginAt lt,row.parent sig (by omega) lt]
  exact cut.before mate

#print axioms stamp
#print axioms activeBase
#print axioms peerBase
#print axioms LayerAt.parent
#print axioms guardResult
#print axioms LayerAt.surface
#print axioms LayerAt.advance
end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

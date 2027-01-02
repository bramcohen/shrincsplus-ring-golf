import SignLogRingReadLayer2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false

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

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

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
  rw [RingWalk.ownBase,stamp]
  rfl

theorem peerBase (A : Accepted) (j : ℕ) :
    RingWalk.otherBase A j = w (initial (other A j) j) := by
  rw [RingWalk.otherBase,stamp]
  rfl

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
  rw [Unpack.guardResult,Unpack.initialQuery,base,lane (Forward.value A 46+12)]
  rfl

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

end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

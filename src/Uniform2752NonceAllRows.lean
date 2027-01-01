import SignLogRingReadCopy2752
/-! See docs/reduction/NonceCount2752.md. -/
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

open RingRows.Twin (SeedPort seedRegs)

variable {N : ℕ → ℕ → Node} {a : MachineState}

structure AllRows (h : Hash) (A : Accepted) (a : MachineState) (N : ℕ → ℕ → Node) : Prop where
  seed : ∀ i, i < width (Forward.depth A) 45 → ∀ v, SeedPort a v i 45 →
    closeAt h (Unpack.tag A) (w (initial i 45)) 135 35 (seedRegs h v) = N 45 i
  parent : ∀ j, 2 ≤ j → j < 45 → ∀ i, i < width (Forward.depth A) j →
    parentAt h (Unpack.tag A) j i (Forward.rowCap j)
      (N (j+1) (2*i%2049),N (j+1) ((2*i+1)%2049)) = N j i

def AllAt (A : Accepted) (N : ℕ → ℕ → Node) (j : ℕ) (s : MachineState) :=
  ∀ i, i < width (Forward.depth A) j → labelAt s j i = N j i

theorem childFits {i b : ℕ} (hi : i < width d j) (hb : b ≤ 1) :
    (2*i+b)%2049 < width d (j+1) := by
  have lo := hi.trans_le (min_le_left _ _ : width d j ≤ 2^(d+j+1))
  apply lt_min _ (Nat.mod_lt _ (by decide))
  rw [show d+(j+1)+1 = d+j+1+1 by omega,pow_succ]
  omega

theorem AllRows.turn (all : AllRows h A a N) (row : RowWay h (Forward.depth A) j s t)
    (lo : 2 ≤ j) (hi : j ≤ 45) (p : Params A s) (fr : Frame a s)
    (input : RowInput (Forward.depth A) j s)
    (above : j < 45 → AllAt A N (j+1) s) : AllAt A N j t := by
  obtain ⟨u,v,first,tags,last,run,_⟩ := row.turn
  have pad : u.getMem 4112 = 0 := (congrFun first 4112).trans p.pad
  have head : u.getMem 4096 = Unpack.tag A := (congrFun first 4096).trans p.head
  have cells := run.cells (RingRows.width_max _ _) hi (p.small hi) pad (input.setup tags)
  intro i bound
  rw [label_move last]
  have cur := cells.data i bound
  rcases eq_or_lt_of_le hi with eq|lt
  · subst j
    obtain ⟨x,port,out⟩ := cur.fresh (tags.seed rfl)
    have keep : Frame s u := fun q _ => congrFun first q
    rw [head] at out
    exact out.symm.trans (all.seed i bound x
      ⟨port.port,port.base,(fr.trans keep).trans port.frame⟩)
  · have out := cur.parent (tags.guard.trans (if_neg lt.ne))
    have l : 2*i%2049 < width (Forward.depth A) (j+1) := childFits (b := 0) bound (by decide)
    have r := childFits (b := 1) bound le_rfl
    rw [head,p.count lt,labelPair,label_move first,above lt _ l,above lt _ r] at out
    exact out.symm.trans (all.parent j lo lt i bound)

theorem AllRows.descend (all : AllRows h A a N) (path : DescentLog h (Forward.depth A) k s t)
    (hi : k ≤ 44) (p : Params A s) (fr : Frame a s)
    (input : RowInput (Forward.depth A) (k+1) s)
    (above : k+2 ≤ 45 → AllAt A N (k+2) s) : AllAt A N 2 t := by
  induction path with
  | done => exact above (by decide)
  | @step k s u t row rest ih =>
    have next := (layer row input p (by omega)).2
    apply ih (by omega) (p.move row.frame) (fr.trans row.frame) next
    intro _
    exact all.turn row (by omega) (by omega) p fr input (fun lt => above (by omega))

theorem AllRows.replayAll (all : AllRows h A a N) (path : DescentLog h (Forward.depth A) 44 a t)
    (p : Params A a) (input : RowInput (Forward.depth A) 45 a) : AllAt A N 2 t :=
  all.descend path le_rfl p (fun _ _ => rfl) input (fun h => by omega)

#print axioms childFits
#print axioms AllRows.turn
#print axioms AllRows.descend
#print axioms AllRows.replayAll
end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

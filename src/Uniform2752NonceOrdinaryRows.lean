import SignLogRingReadCopy2752
/-! See docs/reduction/NonceBeforeOwner2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace OrdinaryRowRead
open Alias29.U2752.Signer.Scan
open Verifier.Unary (Node)
variable {H : Word} {h : Hash}

open RingRows (Frame Safe addr degree width w)
open RingRows.LogCharge (siblingTag guardTag Tags)
open RingRows.Twin (initial atWord cell labelAt closeAt closePlain Computed
  target capRad RowWay PrefixCells RowInput DescentLog parentAt labelPair)
variable {s t u v : MachineState} {d j k : ℕ}

open RingRows.Twin (SeedPort seedRegs)

variable {N : ℕ → ℕ → Node} {a : MachineState}

structure AllRows (h : Hash) (d : ℕ) (H : Word) (a : MachineState) (N : ℕ → ℕ → Node) : Prop where
  head : a.getMem 4096 = H
  pad : a.getMem 4112 = 0
  count : ∀ j, j < 45 → degree a j = Forward.rowCap j
  seed : ∀ i, i < width d 45 → ∀ v, SeedPort a v i 45 →
    closeAt h H (w (initial i 45)) 135 35 (seedRegs h v) = N 45 i
  parent : ∀ j, 2 ≤ j → j < 45 → ∀ i, i < width d j →
    parentAt h H j i (Forward.rowCap j)
      (N (j+1) (2*i%2049),N (j+1) ((2*i+1)%2049)) = N j i

def AllAt (d : ℕ) (N : ℕ → ℕ → Node) (j : ℕ) (s : MachineState) :=
  ∀ i, i < width d j → labelAt s j i = N j i

theorem childFits {i b : ℕ} (hi : i < width d j) (hb : b ≤ 1) :
    (2*i+b)%2049 < width d (j+1) := by
  have lo := hi.trans_le (min_le_left _ _ : width d j ≤ 2^(d+j+1))
  apply lt_min _ (Nat.mod_lt _ (by decide))
  rw [show d+(j+1)+1 = d+j+1+1 by omega,pow_succ]
  omega

theorem AllRows.turn (all : AllRows h d H a N) (row : RowWay h d j s t)
    (lo : 2 ≤ j) (hi : j ≤ 45) (fr : Frame a s)
    (input : RowInput d j s)
    (above : j < 45 → AllAt d N (j+1) s) : AllAt d N j t := by
  obtain ⟨u,v,first,tags,last,run,_⟩ := row.turn
  have pad : u.getMem 4112 = 0 := (congrFun first 4112).trans ((fr 4112 (by decide)).trans all.pad)
  have head : u.getMem 4096 = H := (congrFun first 4096).trans ((fr 4096 (by decide)).trans all.head)
  have count (lt : j < 45) : degree s j = Forward.rowCap j :=
    (fr.degree_eq hi).trans (all.count j lt)
  have small : degree s j < 64 := by
    rcases eq_or_lt_of_le hi with rfl|lt
    · change 35 < 64; decide
    · rw [count lt,Forward.rowCap,if_neg lt.ne]
      unfold Uniform2754.Calls.cap
      split_ifs <;> decide
  have cells := run.cells (RingRows.width_max _ _) hi small pad (input.setup tags)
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
    have l : 2*i%2049 < width d (j+1) := childFits (b := 0) bound (by decide)
    have r := childFits (b := 1) bound le_rfl
    rw [head,count lt,labelPair,label_move first,above lt _ l,above lt _ r] at out
    exact out.symm.trans (all.parent j lo lt i bound)

theorem AllRows.descend (all : AllRows h d H a N) (path : DescentLog h d k s t)
    (hi : k ≤ 44) (fr : Frame a s)
    (input : RowInput d (k+1) s)
    (above : k+2 ≤ 45 → AllAt d N (k+2) s) : AllAt d N 2 t := by
  induction path with
  | done => exact above (by decide)
  | @step k s u t row rest ih =>
    obtain ⟨_,_,_,_,_,_,bounds⟩ := row.turn
    apply ih (by omega) (fr.trans row.frame)
      ⟨input.ok.move row.frame,input.last.move row.frame,fun _ => (bounds input).radix⟩
    intro _
    exact all.turn row (by omega) (by omega) fr input (fun lt => above (by omega))

theorem AllRows.replayAll (all : AllRows h d H a N) (path : DescentLog h d 44 a t)
    (input : RowInput d 45 a) : AllAt d N 2 t :=
  all.descend path le_rfl (fun _ _ => rfl) input (fun h => by omega)

#print axioms childFits
#print axioms AllRows.turn
#print axioms AllRows.descend
#print axioms AllRows.replayAll
end OrdinaryRowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

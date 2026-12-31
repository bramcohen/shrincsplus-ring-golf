import SignLogUpperCharge2752

/-! See SignLogUpperBoard2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

def operands (H : Heap) (i j : ℕ) := (valOf (H.leftRec i),valOf (H.rightRec j))

def rootPair (H : Heap) (i : ℕ) :=
  candidate (H.frame 1).step (H.frame (H.dr 1)).recs (H.frame (H.pa 1)).recs i

def Running (l : Layer) (M : ℕ → List Label) (H : Heap) (a : ℕ) (xs : List Index) : Prop :=
  ∃ n, Board l M H n 0 ∧ Need M H a ∧ Demand (line l M 1) pack n xs

def Walk (l : Layer) (M : ℕ → List Label) (c : Config) (xs : List Index) : Prop :=
  let H := c.H
  match c.phase with
  | .matched i j =>
    ∃ n, Board l M H n H.active ∧ Need M H H.active ∧ Demand (line l M 1) pack n xs ∧
      (line l M H.active).allPairs[H.top.recs.length]? = some (operands H i j)
  | .resume _ => Running l M H (H.active/2) xs
  | .stopped =>
    H.active = 1 ∧ ∃ n i tail, Board l M H n 0 ∧ Demand (line l M 1) pack n tail ∧
      i < (H.frame (H.pa 1)).recs.length ∧
      (H.frame 1).cur = (recAddr l (H.pa 1) i + 28).truncate 32 ∧
      xs = pack (rootPair H i) :: tail
  | _ => Running l M H H.active xs

theorem counter_restate (H : Heap) (t : ℕ) (cu : BitVec 32) (n u j : ℕ) :
    counter (H.restate t cu) n u j = counter H n u j := by
  unfold counter
  rw [restate_recs]

theorem save_track (tr : Track l (line l M H.active) H.active (counter H n u H.active)
    H.top.step cu (H.frame H.supplier).recs (H.frame H.other).recs) :
    OnTrack l M (H.cursored cu) n u H.active := by
  have dr : (H.cursored cu).dr H.active = H.supplier := by
    rw [Heap.dr,restate_step_same]; rfl
  have pa : (H.cursored cu).pa H.active = H.other := by
    rw [Heap.pa,restate_step_same]; rfl
  rw [OnTrack,dr,pa,Heap.cursored,counter_restate,restate_recs,restate_recs,
    restate_frame,if_pos rfl]
  exact tr

theorem Board.advance (b : Board l M H n 0)
    (done : Front (line l M H.active) (counter H n 0 H.active) (H.top.step+1) []) :
    Board l M H.advanced n 0 := by
  apply b.restate (t := H.top.step+1) (cu := 0) (fun _ => rfl) (.inl rfl)
  rw [OnTrack,counter_restate,restate_frame,if_pos rfl]
  exact done

theorem operands_saved (H : Heap) (cu : BitVec 32) (i j : ℕ) :
    operands (H.cursored cu) i j = operands H i j := by
  unfold operands Heap.leftRec Heap.rightRec Heap.lc Heap.cursored
  rw [restate_active,restate_recs,restate_recs]

theorem candidate_eq (H : Heap) (i : ℕ) :
    candidate H.top.step (H.frame H.supplier).recs (H.frame H.other).recs i =
    operands H (H.hitLeft i) (H.hitRight i) := by
  unfold candidate orient operands Heap.hitLeft Heap.hitRight Heap.leftRec Heap.rightRec
    Heap.lc Heap.supplier Heap.other
  rcases Nat.mod_two_eq_zero_or_one H.top.step with e|e <;> rw [e] <;> rfl

theorem Walk.initial (size : Sizes l M) (d : Demand (line l M 1) pack 0 xs) :
    Walk l M (initial l) xs := ⟨0,board_initial l M,need_initial l size.pos,d⟩

#print axioms counter_restate
#print axioms save_track
#print axioms Board.advance
#print axioms operands_saved
#print axioms candidate_eq
#print axioms Walk.initial
end Alias29.U2752.LogHeap.Logical.Upper

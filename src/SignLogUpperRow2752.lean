import SignLogUpperWalk2752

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

variable {c : ℕ}

def RowFront (l : Layer) (M : ℕ → List Label) (H : Heap) (c : ℕ) : Prop :=
  Front (line l M H.active) H.top.recs.length (H.top.step+1)
    (partners H.top.step (H.frame H.supplier).recs (H.frame H.other).recs c)

theorem below_count (H : Heap) (n : ℕ) (two : 2 ≤ H.active) :
    counter H n 0 H.active = H.top.recs.length := by
  rw [counter,if_neg (show H.active ≠ 1 by omega),if_neg (show H.active ≠ 0 by omega)]
  rfl

theorem Board.row_front (b : Board l M H n 0) (two : 2 ≤ H.active)
    (hi : H.active < count l / 2) (nz : H.top.cur ≠ 0) :
    RowFront l M H (H.curIdx l) := by
  have tr := b.track H.active (by omega) hi
  rw [OnTrack,below_count H n two] at tr
  have ne : (H.frame H.active).cur ≠ 0 := nz
  simp only [Track,if_neg ne,if_neg (show H.active ≠ 1 by omega)] at tr
  exact tr

theorem Board.save_row (b : Board l M H n 0) (two : 2 ≤ H.active)
    (ho : H.other < count l) (hc : c ≤ capacity l H.other)
    (rest : Front (line l M H.active) (H.top.recs.length+1) (H.top.step+1)
      (partners H.top.step (H.frame H.supplier).recs (H.frame H.other).recs c)) :
    Board l M (H.cursored ((recAddr l H.other c).truncate 32)) n H.active := by
  let addr := (recAddr l H.other c).truncate 32
  have ne : addr ≠ 0 := rec_trunc_ne ho hc
  have idx : (addr.toNat - (lists l H.other).toNat) / 32 = c := by
    have fit := lists_fit (l := l) ho
    have val := rec_toNat (l := l) ho hc
    rw [show addr = (recAddr l H.other c).truncate 32 from rfl,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,val,Nat.mod_eq_of_lt (by omega)]
    omega
  apply b.restate (t := H.top.step) (cu := addr) (fun _ => rfl) (.inr rfl)
  apply save_track
  have nr : H.active ≠ 1 := by omega
  simp only [Track,if_neg ne,if_neg nr,counter,if_pos rfl]
  rw [← idx] at rest
  exact rest

theorem Board.row (b : Board l M H n 0) (size : Sizes l M)
    (need : Need M H H.active) (d : Demand (line l M 1) pack n xs)
    (two : 2 ≤ H.active) (hi : H.active < count l / 2)
    (len : (H.frame H.other).recs.length = H.rowEnd) (front : RowFront l M H c)
    (L : Ledger) : Walk l M (rowNext l H c L) xs := by
  unfold RowFront at front
  unfold rowNext
  cases hit : firstHit (fun j => H.partTag (c+j) == H.drawnTag) (H.rowEnd-c) with
  | none =>
    rw [← len] at hit
    rw [partners_miss (c := c) (t := H.top.step) (r := (H.frame H.other).recs)
      (d := (H.frame H.supplier).recs) hit] at front
    have done : Front (line l M H.active) (counter H n 0 H.active) (H.top.step+1) [] := by
      rw [below_count H n two]; exact front
    exact ⟨n,b.advance done,need.restate _ _,d⟩
  | some i =>
    rw [← len] at hit
    rw [partners_hit (c := c) (t := H.top.step) (r := (H.frame H.other).recs)
      (d := (H.frame H.supplier).recs) hit] at front
    obtain ⟨rest,read⟩ := front.hit
    have lt := ((firstHit_some _ _ _).mp hit).1
    have ho : H.other < count l := by unfold Heap.other; omega
    have room := b.room size (j := H.other) (by unfold Heap.other; omega) ho
    have save := b.save_row two ho (by omega : c+i+1 ≤ capacity l H.other) rest
    let cu := (recAddr l H.other (c+i+1)).truncate 32
    refine ⟨n,save,need.restate _ _,d,?_⟩
    change (line l M H.active).allPairs[(H.cursored cu).top.recs.length]? =
      some (operands (H.cursored cu) (H.hitLeft (c+i)) (H.hitRight (c+i)))
    rw [operands_saved,Heap.cursored,restate_top]
    rw [candidate_eq] at read
    exact read

#print axioms below_count
#print axioms Board.row_front
#print axioms Board.save_row
#print axioms Board.row
end Alias29.U2752.LogHeap.Logical.Upper

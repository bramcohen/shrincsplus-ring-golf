import SignLogUpperUpdate2752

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

structure Sizes (l : Layer) (M : ℕ → List Label) : Prop where
  pos : ∀ j, 2 ≤ j → j < count l → 0 < (M j).length
  cap : ∀ j, 2 ≤ j → j < count l → (M j).length ≤ capacity l j
  pairs : ∀ j, 2 ≤ j → j < count l / 2 → (M j).length ≤ (line l M j).allPairs.length

variable {x : Index}

theorem Sizes.demand (size : Sizes l M)
    (d : Demand (line l M 1) pack n (x::xs)) (need : Need M H j)
    (lo : 1 ≤ j) (hi : j < count l / 2) :
    counter H n 0 j < (line l M j).allPairs.length := by
  by_cases root : j = 1
  · subst j
    exact d.need
  · have two : 2 ≤ j := by omega
    rw [counter,if_neg root,if_neg (show j ≠ 0 by omega),Nat.add_zero]
    exact Nat.lt_of_lt_of_le (need j (UpPath.self j) two) (size.pairs j two hi)

theorem dr_list (M : ℕ → List Label) (H : Heap) (j : ℕ) :
    M (H.dr j) = if (H.frame j).step % 2 = 0 then M (2*j) else M (2*j+1) := by
  unfold Heap.dr
  split <;> congr 1 <;> omega

theorem pa_list (M : ℕ → List Label) (H : Heap) (j : ℕ) :
    M (H.pa j) = if (H.frame j).step % 2 = 0 then M (2*j+1) else M (2*j) := by
  unfold Heap.pa
  split <;> congr 1 <;> omega

theorem Board.descend (b : Board l M H n 0) (sh : Shape l H none)
    (need : Need M H H.active) (lo : 1 ≤ H.active) (hi : H.active < count l / 2)
    (z : H.top.cur = 0) (more : counter H n 0 H.active < (line l M H.active).allPairs.length) :
    Need M H.descend H.supplier := by
  have draw := ((b.track _ lo hi).zero z).draw more
  have no : ¬ H.made none H.active := by rw [made_none]; exact fun e => e z
  have sz := sh.drawn _ lo hi
  rw [if_neg no,Nat.add_zero] at sz
  intro j up two
  rcases UpPath.child (A := H.active) (b := H.top.step % 2) (Nat.mod_lt _ (by decide)) up with e|old
  · subst j
    change (H.frame (H.dr H.active)).recs.length < (M (H.dr H.active)).length
    rw [sz,dr_list]
    exact draw.1
  · exact need j old two

theorem Board.charge (b : Board l M H n 0) {r : Option ℕ} (sh : Shape l H r)
    (lo : 1 ≤ j) (hi : j < count l / 2) (z : (H.frame j).cur = 0) (made : H.made r j)
    (more : counter H n 0 j < (line l M j).allPairs.length) :
    Front (line l M j) (counter H n 0 j) ((H.frame j).step+1)
      (partners (H.frame j).step (H.frame (H.dr j)).recs (H.frame (H.pa j)).recs 0) := by
  have prev := (b.track j lo hi).zero z
  have a := (b.data (H.dr j) (by unfold Heap.dr; omega) (by unfold Heap.dr; omega)).2
  have c := (b.data (H.pa j) (by unfold Heap.pa; omega) (by unfold Heap.pa; omega)).2
  have drawn := sh.drawn j lo hi
  rw [if_pos made] at drawn
  rw [dr_half,dr_list,drawn] at a
  rw [pa_half,pa_list,sh.partner j lo hi] at c
  have eq := partners_row (t := (H.frame j).step) (xs := M (2*j)) (ys := M (2*j+1))
    a c (prev.draw more).1
  rw [eq]
  exact prev.charge more

theorem Board.room (b : Board l M H n u) (size : Sizes l M)
    (lo : 2 ≤ j) (hi : j < count l) : (H.frame j).recs.length ≤ capacity l j :=
  Nat.le_trans (b.data j lo hi).1 (size.cap j lo hi)

#print axioms Sizes.demand
#print axioms dr_list
#print axioms pa_list
#print axioms Board.descend
#print axioms Board.charge
#print axioms Board.room
end Alias29.U2752.LogHeap.Logical.Upper

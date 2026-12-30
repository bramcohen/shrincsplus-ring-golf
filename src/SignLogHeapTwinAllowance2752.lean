import SignLogHeapRuleMatch2752

/-!
The twin-loop allowance of the paid traversal (`docs/reduction/SignLogAtRequestTraversal2752.md`,
"A budget at every lower search boundary"; cost plan H9, the `T` part):

    T = Σ_{j ∈ F} 7 · (c_j (c_j − 1)/2 − n_j (n_j − 1)/2)

over a set `F` of nonroot frames, with `c_j` the capacity and `n_j` the record count.

* `allowT_matched`: a nonroot match at an active frame `A ∈ F` with `n_A < c_A` lowers `T` by exactly
  `7 n_A`. The twin scan of that match costs at most `7 n_A + 2` steps
  (`SignerLog.Scan.PathWindow.scan_twins`). The drop pays the `7 n_A`, and the `2` goes to the fixed
  per-reservation allowance.
* `allowT_le`: `T ≤ 7 Σ_{j∈F} c_j (c_j − 1)/2`, the starting value.

Hypotheses: `A ∈ F` and a free slot at `A`. A match only happens at a frame with a free slot, so the
two always hold together.
-/

namespace Alias29.U2752.LogHeap.Logical
open Signer.Scan.Attached (Layer)
set_option autoImplicit false

variable {l : Layer} {H : Heap} {li ri : ℕ} {v : BitVec 256} {tw : Option ℕ}

/-- `x (x − 1) / 2`. -/
def tri (x : ℕ) : ℕ := x * (x - 1) / 2

theorem tri_succ (x : ℕ) : tri (x+1) = tri x + x := by
  unfold tri
  cases x with
  | zero => rfl
  | succ y =>
    rw [show y + 1 + 1 - 1 = y + 1 by omega,show y + 1 - 1 = y by omega]
    have : (y+1+1) * (y+1) = y * (y+1) + 2 * (y+1) := by ring
    rw [this,Nat.add_mul_div_left _ _ (by decide)]
    have e : y * (y+1) = (y+1) * y := Nat.mul_comm _ _
    rw [e]

theorem tri_mono {x y : ℕ} (h : x ≤ y) : tri x ≤ tri y :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

/-- The twin allowance of frame `j`. -/
def frameT (l : Layer) (H : Heap) (j : ℕ) : ℕ := 7 * (tri (capacity l j) - tri (H.frame j).recs.length)

/-- `T` over the frames `F`. -/
def allowT (l : Layer) (H : Heap) (F : Finset ℕ) : ℕ := ∑ j ∈ F, frameT l H j

theorem matched_frame_other {j : ℕ} (ne : j ≠ H.active) :
    (H.matched l li ri v tw).frame j = H.frame j := by
  simp only [Heap.matched,Function.update_apply,if_neg ne]

theorem matched_frame_self :
    (H.matched l li ri v tw).frame H.active = matchedFrame l H li ri v tw := by
  simp [Heap.matched]

/-- A nonroot match at `A ∈ F` with a free slot lowers `T` by `7 n_A`. -/
theorem allowT_matched (F : Finset ℕ) (mem : H.active ∈ F)
    (room : H.top.recs.length < capacity l H.active) :
    allowT l (H.matched l li ri v tw) F + 7 * H.top.recs.length = allowT l H F := by
  unfold allowT
  rw [← Finset.add_sum_erase _ _ mem,← Finset.add_sum_erase _ _ mem]
  have rest : ∑ j ∈ F.erase H.active, frameT l (H.matched l li ri v tw) j =
      ∑ j ∈ F.erase H.active, frameT l H j := by
    apply Finset.sum_congr rfl
    intro j hj
    unfold frameT
    rw [matched_frame_other (Finset.ne_of_mem_erase hj)]
  rw [rest]
  unfold frameT
  rw [matched_frame_self,matchedFrame_length]
  have top : H.top = H.frame H.active := rfl
  rw [← top]
  have s := tri_succ H.top.recs.length
  have m := tri_mono (show H.top.recs.length + 1 ≤ capacity l H.active by omega)
  omega

theorem allowT_le (F : Finset ℕ) : allowT l H F ≤ 7 * ∑ j ∈ F, tri (capacity l j) := by
  unfold allowT frameT
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _)

end Alias29.U2752.LogHeap.Logical

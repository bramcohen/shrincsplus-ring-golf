import SignLogHeapRuleAppend2752

/-!
The root comparison allowance of the paid traversal (`docs/reduction/SignLogAtRequestTraversal2752.md`,
"A budget at every lower search boundary"; cost plan H9, the `D` part):

    D = 1280 · Rfree + Σ 5 r (256 − r)

over the 128 buckets of both root children, with `r` the bucket length and `Rfree` the free slots of
the two root children.

* `allowD l H` is that quantity, read from the logical heap.
* `allowD_appended`: a successful append against a bucket of length `r < 256` lowers `D` by exactly
  `5 + 10 r`. The successful helper run itself costs `10 r + 10` steps from 0x3c54
  (`LogHeads.Append.indexed_exact`). The `10 r` comparisons are paid by this drop, and the fixed
  part goes to the per-reservation body allowance.

Hypotheses: the active frame is a root child with a free slot, the label is below 128 and the
bucket has fewer than 256 records. They hold together whenever the append succeeds (`Accept` needs
the length below 256, `Appended.label_lt` gives the label bound).
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
set_option autoImplicit false

variable {l : Layer} {H : Heap} {li ri : ℕ} {v : BitVec 256}

/-- The length of bucket `b` of frame `j`. -/
def bucketLen (H : Heap) (j b : ℕ) : ℕ := (tagIdx (H.frame j) b).length

/-- The comparison allowance of one root child. -/
def childAllow (H : Heap) (j : ℕ) : ℕ :=
  ∑ b ∈ Finset.range 128, 5 * bucketLen H j b * (256 - bucketLen H j b)

/-- The free slots of root child `j`. -/
def childFree (l : Layer) (H : Heap) (j : ℕ) : ℕ := capacity l j - (H.frame j).recs.length

/-- `D = 1280 · Rfree + Σ 5 r (256 − r)`. -/
def allowD (l : Layer) (H : Heap) : ℕ :=
  1280 * (childFree l H 2 + childFree l H 3) + childAllow H 2 + childAllow H 3

theorem step_identity {r : ℕ} (hr : r < 256) :
    5 * (r+1) * (256 - (r+1)) + 5 + 10 * r = 1280 + 5 * r * (256 - r) := by
  obtain ⟨q,hq⟩ : ∃ q, 255 = r + q := ⟨255 - r,by omega⟩
  rw [show 256 - (r+1) = q by omega,show 256 - r = q + 1 by omega,
    show (1280 : ℕ) = 5 * r + 5 * q + 5 by omega]
  ring

theorem appended_frame_other (H : Heap) {j : ℕ} (ne : j ≠ H.active) :
    (H.appended l li ri v).frame j = H.frame j := by
  simp only [Heap.appended,Function.update_apply,if_neg ne]

theorem appended_frame_self (H : Heap) :
    (H.appended l li ri v).frame H.active = appendedFrame l H li ri v := by
  simp [Heap.appended]

theorem bucket_appended (H : Heap) (b : ℕ) (hb : b < 128) (lab : H.label l v < 128) :
    bucketLen (H.appended l li ri v) H.active b =
      bucketLen H H.active b + if b = H.label l v then 1 else 0 := by
  unfold bucketLen
  rw [appended_frame_self,tagIdx_appended,List.length_append]
  congr 1
  by_cases e : b = H.label l v
  · subst e
    rw [if_pos (show BitVec.ofNat 32 (v.toNat % 2^120 % LogHeap.modulus l (H.active / 2)) =
      BitVec.ofNat 32 (H.label l v) from rfl),if_pos rfl]; rfl
  · rw [if_neg (show ¬ (BitVec.ofNat 32 (v.toNat % 2^120 % LogHeap.modulus l (H.active / 2)) =
      BitVec.ofNat 32 b) from ofNat_ne lab hb (Ne.symm e)),if_neg e]; rfl

theorem childAllow_appended (H : Heap) (lab : H.label l v < 128)
    (r256 : bucketLen H H.active (H.label l v) < 256) :
    childAllow (H.appended l li ri v) H.active + 10 * bucketLen H H.active (H.label l v) =
      childAllow H H.active + 1275 := by
  unfold childAllow
  have mem : H.label l v ∈ Finset.range 128 := Finset.mem_range.2 lab
  rw [← Finset.add_sum_erase _ _ mem,← Finset.add_sum_erase _ _ mem]
  have rest : ∑ b ∈ (Finset.range 128).erase (H.label l v),
        5 * bucketLen (H.appended l li ri v) H.active b * (256 - bucketLen (H.appended l li ri v) H.active b) =
      ∑ b ∈ (Finset.range 128).erase (H.label l v),
        5 * bucketLen H H.active b * (256 - bucketLen H H.active b) := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_erase,Finset.mem_range] at hb
    rw [bucket_appended H b hb.2 lab,if_neg hb.1,Nat.add_zero]
  rw [rest,bucket_appended H _ lab lab,if_pos rfl]
  have := step_identity r256
  generalize bucketLen H H.active (H.label l v) = r at *
  generalize (∑ b ∈ (Finset.range 128).erase (H.label l v),
    5 * bucketLen H H.active b * (256 - bucketLen H H.active b)) = S
  generalize 5 * (r + 1) * (256 - (r + 1)) = A' at *
  generalize 5 * r * (256 - r) = A at *
  omega

/-- A successful append against a bucket of length `r` lowers `D` by `5 + 10 r`. -/
theorem allowD_appended (one : H.active = 2 ∨ H.active = 3)
    (room : H.top.recs.length < capacity l H.active) (lab : H.label l v < 128)
    (r256 : bucketLen H H.active (H.label l v) < 256) :
    allowD l (H.appended l li ri v) + 5 + 10 * bucketLen H H.active (H.label l v) = allowD l H := by
  have ca := childAllow_appended (li := li) (ri := ri) H lab r256
  have len : (appendedFrame l H li ri v).recs.length = H.top.recs.length + 1 := appended_len l H li ri v
  have top : H.top = H.frame H.active := rfl
  unfold allowD childFree
  rcases one with e|e
  · have o3 : (H.appended l li ri v).frame 3 = H.frame 3 := appended_frame_other H (by omega)
    have a3 : childAllow (H.appended l li ri v) 3 = childAllow H 3 := by
      unfold childAllow bucketLen; rw [o3]
    have s2 : (H.appended l li ri v).frame 2 = appendedFrame l H li ri v := by
      rw [← e]; exact appended_frame_self H
    rw [e] at ca room
    rw [o3,a3,s2,len,top,e]
    rw [top,e] at room
    omega
  · have o2 : (H.appended l li ri v).frame 2 = H.frame 2 := appended_frame_other H (by omega)
    have a2 : childAllow (H.appended l li ri v) 2 = childAllow H 2 := by
      unfold childAllow bucketLen; rw [o2]
    have s3 : (H.appended l li ri v).frame 3 = appendedFrame l H li ri v := by
      rw [← e]; exact appended_frame_self H
    rw [e] at ca room
    rw [o2,a2,s3,len,top,e]
    rw [top,e] at room
    omega

end Alias29.U2752.LogHeap.Logical

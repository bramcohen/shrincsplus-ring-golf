import SignLogHeapRootRow2752

/-!
The successor of the root row as a function of the logical heap (deterministic restatement, see
`docs/reduction/LowerSearchDet2752.md`).

* `Heap.rootChain l H`: the bucket list of the root tag at the root's partner child,
  `tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag`.
* `linkAfter cu P`: the part of `P` after the first entry whose link word is `cu`.
* `Heap.rootRest l H`: what the root row still scans: the whole list when CUR(1) is zero, else the
  list after the entry CUR(1) names. Its head, if any, is the root row's hit.
* `tagged_nodup`, `link_inj`: the entries of a bucket list are distinct, and so are their link
  words.
* `linkAfter_split`: on a list without repeated link words, `linkAfter` of the link of `x` in
  `U ++ x :: V` is `V`.
* `rootRest_row`: under the `RootCur` split of `Shape.root`, `rootRest l H = V`.
  `rootRest_zero`: with CUR(1) zero it is the whole list.

Hypotheses: none.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr seekPC)
set_option autoImplicit false

variable {l : Layer} {H : Heap} {j : ℕ}

/-- The bucket list the root row scans. -/
def Heap.rootChain (l : Layer) (H : Heap) : List Word :=
  tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag

/-- The part of a bucket list after the entry whose link word is `cu`. -/
def linkAfter (cu : BitVec 32) : List Word → List Word
  | [] => []
  | x :: V => if (x + 28).truncate 32 = cu then V else linkAfter cu V

/-- What the root row still scans. -/
def Heap.rootRest (l : Layer) (H : Heap) : List Word :=
  if (H.frame 1).cur = 0 then H.rootChain l else linkAfter (H.frame 1).cur (H.rootChain l)

theorem tagged_nodup {F : Frame} {b : ℕ} (hj : j < count l) (room : F.recs.length ≤ capacity l j) :
    (tagged l F j b).Nodup := by
  unfold tagged
  apply List.Nodup.map_on _ (List.nodup_range.filter _)
  intro x hx y hy e
  rw [List.mem_filter,List.mem_range] at hx hy
  have := congrArg BitVec.toNat e
  rw [rec_toNat hj (by omega),rec_toNat hj (by omega)] at this
  omega

theorem link_inj {F : Frame} {b : ℕ} {x y : Word} (hj : j < count l)
    (room : F.recs.length ≤ capacity l j) (hx : x ∈ tagged l F j b) (hy : y ∈ tagged l F j b)
    (e : (x + 28).truncate 32 = (y + 28).truncate 32) : x = y := by
  have ex := (tagged_link hj room hx).1
  have ey := (tagged_link hj room hy).1
  have : ((x + 28).truncate 32).zeroExtend 64 = ((y + 28).truncate 32).zeroExtend 64 := by rw [e]
  rw [ex,ey] at this
  exact add_right_cancel this

theorem linkAfter_split {x : Word} {V : List Word} :
    ∀ (U P : List Word), P.Nodup →
      (∀ u ∈ P, (u + 28).truncate 32 = (x + 28).truncate 32 → u = x) →
      P = U ++ x :: V → linkAfter ((x + 28).truncate 32) P = V
  | [], _, _, _, e => by subst e; simp [linkAfter]
  | u :: U, _, nd, inj, e => by
    subst e
    have nd' := nd
    rw [List.cons_append,List.nodup_cons] at nd'
    have ne : (u + 28).truncate 32 ≠ (x + 28).truncate 32 := by
      intro q
      have := inj u (by simp) q
      subst this
      exact nd'.1 (by simp)
    simp only [List.cons_append,linkAfter,if_neg ne]
    exact linkAfter_split U _ nd'.2 (fun v hv => inj v (List.mem_cons_of_mem _ hv)) rfl

theorem rootRest_row {U V : List Word} {x : Word} (pl : H.pa 1 < count l)
    (room : (H.frame (H.pa 1)).recs.length ≤ capacity l (H.pa 1))
    (cz : (H.frame 1).cur ≠ 0) (split : H.rootChain l = U ++ x :: V)
    (ce : (H.frame 1).cur = (x + 28).truncate 32) : H.rootRest l = V := by
  unfold Heap.rootRest
  rw [if_neg cz,ce]
  have xm : x ∈ H.rootChain l := by rw [split]; simp
  exact linkAfter_split U _ (tagged_nodup pl room)
    (fun u hu q => link_inj pl room hu xm q) split

theorem rootRest_zero (c0 : (H.frame 1).cur = 0) : H.rootRest l = H.rootChain l := by
  unfold Heap.rootRest; rw [if_pos c0]

end Alias29.U2752.LogHeap.Logical

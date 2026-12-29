import RetainBands2752

namespace RetainPacked2752.Products
open RetainBatch2752
set_option autoImplicit false
set_option maxHeartbeats 3000000

def keepBand (u q c lo hi : Nat) (xs : Bundles Row) :=
  radix stateIndex 27 (render (cachedVec u 1 q)
    (xs.filter fun x => decide (c = x.1.k+x.1.n ∧ lo ≤ min x.1.k 5 ∧ min x.1.k 5 ≤ hi)))

theorem keepBand_split (F : Output → Nat) (u q c m : Nat)
    (xs : Bundles Row) :
    value F (keepBand u q c 0 (m+1) xs) =
    value F (keepBand u q c 0 m xs) + value F (keepBand u q c (m+1) (m+1) xs) := by
  simp only [keepBand, radix_eq]
  rw [filtered F u 1 q (fun a => decide (c = a.k+a.n ∧ 0 ≤ min a.k 5 ∧ min a.k 5 ≤ m+1)),
    filtered F u 1 q (fun a => decide (c = a.k+a.n ∧ 0 ≤ min a.k 5 ∧ min a.k 5 ≤ m)),
    filtered F u 1 q (fun a => decide (c = a.k+a.n ∧ m+1 ≤ min a.k 5 ∧ min a.k 5 ≤ m+1))]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, decide_eq_true_eq] at ih ⊢
    split <;> split <;> split <;> omega

def startParts (u q c : Nat) (xs : Bundles Row) :=
  radix stateIndex 27
    (keepBand u q c 0 0 xs ++ keepBand u q c 1 1 xs ++ keepBand u q c 2 2 xs ++
     keepBand u q c 3 3 xs ++ keepBand u q c 4 4 xs ++ keepBand u q c 5 5 xs)

theorem startParts_eq (F : Output → Nat) (u q c : Nat) (xs : Bundles Row) :
    value F (band u 1 q c c xs) = value F (startParts u q c xs) := by
  have hi : band u 1 q c c xs = keepBand u q c 0 5 xs := by
    have h : (fun x : Row × Vec => decide (c ≤ x.1.k+x.1.n ∧ x.1.k+x.1.n ≤ c)) =
        (fun x => decide (c = x.1.k+x.1.n ∧ 0 ≤ min x.1.k 5 ∧ min x.1.k 5 ≤ 5)) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    unfold band keepBand
    rw [h]
  rw [hi, startParts, radix_eq, keepBand_split F u q c 4,
    keepBand_split F u q c 3, keepBand_split F u q c 2,
    keepBand_split F u q c 1, keepBand_split F u q c 0]
  simp only [append_eq, Nat.add_assoc]

end RetainPacked2752.Products

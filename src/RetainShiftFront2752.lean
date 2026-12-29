import RetainShiftSides2752

namespace RetainShiftPack2752
open RetainWarmLink2752 (input anchor_eq)
open WarmSource2752 (pad)
open WarmBanks2752 (Book valid checkFront fetchFront banks front_sound)
open RetainFrontFields2752 (largest)
set_option autoImplicit false
set_option maxHeartbeats 1700000

def check (μ q z m k : Nat) (big : Bool) (d : Fin 4) (D : Nat) (book : Book) :=
  let x := input q z big
  [false,true].all fun far => valid (checkFront D) book
    (WarmFront2752.side (pad x 170) x.policy (roots μ q z m k) d.val far)

def word (μ q z m k : Nat) (big : Bool) (d : Fin 4) (D : Nat) (book : Book) :=
  let x := input q z big
  WarmFront2752.result D (pad x 170) x.policy (roots μ q z m k) d.val
    (WarmBanks2752.read (fetchFront D) book)

theorem digit {μ q z m k D : Nat} {big : Bool} {d : Fin 4} {book : Book}
    (hq : q ≤ 28) (ok : check μ q z m k big d D book = true)
    (n i : Nat) (hn : n ≤ D) (hi : i ≤ n) :
    WarmRead2752.entry (WarmFront2752.box D) (word μ q z m k big d D book) n 0 i =
      RetainFrontFields2752.rows μ q z d k m big n 0 i := by
  have hp : pad (input q z big) 170 ≤ 194 := by
    cases big <;> simp [pad,input] <;> omega
  have e := WarmFront2752.price (roots := roots μ q z m k) (policy := (input q z big).policy)
    (fetch := WarmBanks2752.read (fetchFront D) book) hp d.isLt
    (fun far => banks (front_sound D) (List.all_eq_true.mp ok far (by cases far <;> simp)))
    n i hn hi
  rw [WarmFront2752.rows, side_eq, side_eq, WarmAnchor2752.joint, anchor_eq q big hq] at e
  exact e

theorem largest_congr {a b : Nat → Nat} {h : Nat} (eq : ∀ t ≤ h, a t = b t) :
    largest a h = largest b h := by
  induction h with
  | zero => exact eq _ (Nat.le_refl _)
  | succ h ih =>
    rw [largest, largest, ih (fun i hi => eq i (by omega)), eq _ (Nat.le_refl _)]

def group (r q z b m : Nat) (big : Bool) (d : Fin 4) (D : Nat)
    (book : Nat → Book) (n i : Nat) :=
  largest (fun t => WarmRead2752.entry (WarmFront2752.box D)
    (word (r+t) q z m (q-b) big d D (book t)) n 0 i) (min r (q-b-r))

theorem group_eq {r q z b m D : Nat} {big : Bool} {d : Fin 4} {book : Nat → Book}
    (hq : q ≤ 28)
    (ok : ∀ t ≤ min r (q-b-r), check (r+t) q z m (q-b) big d D (book t) = true)
    (n i : Nat) (hn : n ≤ D) (hi : i ≤ n) :
    group r q z b m big d D book n i = RetainFrontFields2752.block r q z d b m big n i := by
  apply largest_congr
  exact fun t ht => digit hq (ok t ht) n i hn hi

end RetainShiftPack2752

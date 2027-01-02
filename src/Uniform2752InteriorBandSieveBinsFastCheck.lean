import Uniform2752InteriorBandSieveBinsTab

/-!
Kernel-memoized equivalent of `Uniform2752InteriorBandSieveBinsTab.goodE`.
Forces the 21 `aggN eta' col` integers and 129 `wtN i g` integers once per
`goodEFast` call, and forces `keyRows` and `gsumFast` once per `M`.
-/

namespace Uniform2752InteriorBandSieveBinsFastCheck
open Uniform2752InteriorBandSievePacked
open Uniform2752InteriorBandSieveBinsPack
open Uniform2752InteriorBandSieveBinsTab

def forceNat {β : Type} (n : Nat) (k : Nat → β) : β :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceNat_eq {β : Type} (n : Nat) (k : Nat → β) : forceNat n k = k n := by
  cases n <;> rfl

def forceNatList {β : Type} : List Nat → (List Nat → β) → β
  | [], k => k []
  | a :: as, k =>
    forceNat a fun a' =>
      forceNatList as fun as' =>
        k (a' :: as')

theorem forceNatList_eq {β : Type} :
    ∀ (l : List Nat) (k : List Nat → β), forceNatList l k = k l
  | [], _ => rfl
  | a :: as, k => by
    simp only [forceNatList, forceNat_eq, forceNatList_eq as]

def forcePairs {β : Type} : List (Nat × Nat) → (List (Nat × Nat) → β) → β
  | [], k => k []
  | (a, b) :: rest, k =>
    forceNat a fun a' =>
      forceNat b fun b' =>
        forcePairs rest fun rest' =>
          k ((a', b') :: rest')

theorem forcePairs_eq {β : Type} :
    ∀ (l : List (Nat × Nat)) (k : List (Nat × Nat) → β), forcePairs l k = k l
  | [], _ => rfl
  | (a, b) :: rest, k => by
    simp only [forcePairs, forceNat_eq, forcePairs_eq rest]

def forceKeyRows {β : Type} :
    List (Nat × List (Nat × Nat)) → (List (Nat × List (Nat × Nat)) → β) → β
  | [], k => k []
  | (g, ps) :: rest, k =>
    forceNat g fun g' =>
      forcePairs ps fun ps' =>
        forceKeyRows rest fun rest' =>
          k ((g', ps') :: rest')

theorem forceKeyRows_eq {β : Type} :
    ∀ (l : List (Nat × List (Nat × Nat))) (k : List (Nat × List (Nat × Nat)) → β),
      forceKeyRows l k = k l
  | [], _ => rfl
  | (g, ps) :: rest, k => by
    simp only [forceKeyRows, forceNat_eq, forcePairs_eq, forceKeyRows_eq rest]

def zipSum (i s : Nat) : List Nat → List Nat → Nat
  | g :: gs, w :: ws => (if i ≤ g then fieldAt 72 s g * w else 0) + zipSum i s gs ws
  | _, _ => 0

theorem zipSum_map_right (i s : Nat) (wtFn : Nat → Nat) :
    ∀ (l : List Nat),
      zipSum i s l (l.map wtFn) =
        (l.map fun g => if i ≤ g then fieldAt 72 s g * wtFn g else 0).sum
  | [] => rfl
  | g :: gs => by
    simp only [List.map_cons, List.sum_cons, zipSum, zipSum_map_right i s wtFn gs]

def allZip {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | a :: as, b :: bs => p a b && allZip p as bs
  | _, _ => true

theorem allZip_map_right {α β : Type} (p : α → β → Bool) (g : α → β) :
    ∀ (l : List α), allZip p l (l.map g) = l.all (fun x => p x (g x))
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, allZip, List.all_cons, allZip_map_right p g xs]

theorem list_all_congr {α : Type} {f g : α → Bool} :
    ∀ (l : List α), (∀ x, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x, list_all_congr xs h]

def gsumFast (aggCols : List Nat) (m : Nat) : Nat :=
  (aggCols.map fun a => sliceN 72 a (m * 129) 129).sum

theorem gsumFast_eq (eta' m : Nat) :
    gsumFast ((List.range 21).map (aggN eta')) m = gsumN m eta' := by
  unfold gsumFast gsumN
  rw [List.map_map]
  rfl

def gapListFast (aggCols : List Nat) (m : Nat) : List Nat :=
  forceNat (gsumFast aggCols m) fun gs =>
    (List.range 129).filter fun g => !(m == 3 && g == 0) && (fieldAt 72 gs g != 0)

theorem gapListFast_eq (eta' m : Nat) :
    gapListFast ((List.range 21).map (aggN eta')) m = gapListN m eta' := by
  simp only [gapListFast, forceNat_eq, gsumFast_eq, gapListN]

def rowSumFast (i : Nat) (wts : List Nat) (a m : Nat) : Nat :=
  forceNat (sliceN 72 a (m * 129) 129) fun s =>
    zipSum i s (List.range 129) wts

theorem rowSumFast_eq (i M eta' col : Nat) :
    rowSumFast i ((List.range 129).map (wtN i)) (aggN eta' col) (M - i) =
      rowSum i M eta' col := by
  simp only [rowSumFast, forceNat_eq, zipSum_map_right, rowSum, aval]

def checkMFast (i : Nat) (rows : Rows) (eta' part : Nat)
    (aggCols wts : List Nat) (M : Nat) : Bool :=
  (M / 12 != part) ||
    forceKeyRows (keyRows rows M eta') fun kr =>
    forceNatList (gapListFast aggCols M) fun gl =>
      if i ≤ M ∧ gl.isEmpty = false then
        forceNat (2 ^ (W2 * (gl.foldl max 0 + 1))) fun modPow =>
          allZip (fun col a =>
            forcePairs (colRow kr col) fun cr =>
              Desc 129 cr &&
              cr.all (fun x => decide (x.2 < 2 ^ 288)) &&
              (rowSumFast i wts a (M - i) % modPow == encW 288 cr))
            (List.range 21) aggCols
      else
        allZip (fun col _ =>
          forcePairs (colRow kr col) fun cr =>
            Desc 129 cr &&
            cr.all (fun x => decide (x.2 < 2 ^ 288)) &&
            (0 == encW 288 cr))
          (List.range 21) aggCols

theorem checkMFast_eq (i : Nat) (rows : Rows) (eta' part M : Nat) :
    checkMFast i rows eta' part
      ((List.range 21).map (aggN eta'))
      ((List.range 129).map (wtN i)) M =
    ((M / 12 != part) || (List.range 21).all fun col =>
      Desc 129 (colRow (keyRows rows M eta') col) &&
      (colRow (keyRows rows M eta') col).all (fun x => decide (x.2 < 2 ^ 288)) &&
      (rowN i M eta' col == encW 288 (colRow (keyRows rows M eta') col))) := by
  unfold checkMFast
  rw [forceKeyRows_eq, forceNatList_eq, gapListFast_eq]
  by_cases h : i ≤ M ∧ (gapListN M eta').isEmpty = false
  · rw [if_pos h, forceNat_eq, allZip_map_right]
    congr 1
    apply list_all_congr
    intro col
    rw [forcePairs_eq, rowSumFast_eq, rowN, if_pos h]
  · rw [if_neg h, allZip_map_right]
    congr 1
    apply list_all_congr
    intro col
    rw [forcePairs_eq, rowN, if_neg h]

def goodEFast (i : Nat) (rows : Rows) (eta' part : Nat) : Bool :=
  forceNatList ((List.range 21).map (aggN eta')) fun aggCols =>
  forceNatList ((List.range 129).map (wtN i)) fun wts =>
    (List.range 34).all (checkMFast i rows eta' part aggCols wts)

theorem goodEFast_eq (i : Nat) (rows : Rows) (eta' part : Nat) :
    goodEFast i rows eta' part = goodE i rows eta' part := by
  unfold goodEFast goodE
  rw [forceNatList_eq, forceNatList_eq]
  apply list_all_congr
  intro M
  exact checkMFast_eq i rows eta' part M

theorem goodEFast_sound {i : Nat} {rows : Rows} {eta' part : Nat}
    (h : goodEFast i rows eta' part = true) : goodE i rows eta' part = true := by
  rwa [← goodEFast_eq]

#print axioms goodEFast_sound

end Uniform2752InteriorBandSieveBinsFastCheck

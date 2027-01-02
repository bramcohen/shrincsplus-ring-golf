import FastEndBook2752
import Alias29PinAllMemo

/-! Verified bottom-up List DP for FastEnd.second and FastEnd.full over a+r ≤ 29.
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd
open FastRows

private theorem fetch {α : Type} (x : α) (f : Nat → α) {d n : Nat} (h : d < n) :
    (((List.range n).map f)[d]?).getD x = f d := by
  simp [List.getElem?_eq_getElem, h]

private theorem acc_congr {f g : Nat → Nat} {m : Nat} (h : ∀ i < m, f i = g i) :
    acc f m = acc g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [acc]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private theorem total_congr {f g : Nat → Int} {m : Nat} (h : ∀ i < m, f i = g i) :
    total f m = total g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [total]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private theorem diff_congr {f g : Nat → Int} {d : Nat} (h : ∀ i ≤ d, f i = g i) :
    diff f d = diff g d := by
  induction d generalizing f g with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ d ih =>
    exact ih fun i hi => by rw [h (i + 1) (by omega), h i (by omega)]

def array2 {α : Type} (m n : Nat) (F : Nat → Nat → α) : List (List α) :=
  (List.range (m + 1)).map fun i => (List.range (n + 1)).map (F i)

def array2T {α : Type} (a : Nat) (F : Nat → Nat → α) : List (List α) :=
  (List.range (a + 1)).map fun k => (List.range (a - k + 1)).map (F k)

def entry2 {α : Type} (z : α) (A : List (List α)) (i j : Nat) : α :=
  ((A[i]?).getD [])[j]?.getD z

def array3T {α : Type} (m a : Nat) (F : Nat → Nat → Nat → α) : List (List (List α)) :=
  (List.range (m + 1)).map fun d =>
    (List.range (a + 1)).map fun c =>
      (List.range (a - c + 1)).map (F d c)

def entry3T {α : Type} (z : α) (A : List (List (List α))) (d c r : Nat) : α :=
  (((A[d]?).getD [])[c]?.getD [])[r]?.getD z

private theorem getArray2 {α : Type} (z : α) (F : Nat → Nat → α) {m n i j : Nat}
    (hi : i ≤ m) (hj : j ≤ n) :
    entry2 z (array2 m n F) i j = F i j := by
  unfold array2 entry2
  rw [fetch [] _ (show i < m + 1 by omega), fetch z _ (show j < n + 1 by omega)]

private theorem getArray2T {α : Type} (z : α) (F : Nat → Nat → α) {a k h : Nat}
    (hkh : k + h ≤ a) :
    entry2 z (array2T a F) k h = F k h := by
  unfold array2T entry2
  rw [fetch [] _ (show k < a + 1 by omega), fetch z _ (show h < a - k + 1 by omega)]

private theorem getArray3T {α : Type} (z : α) (F : Nat → Nat → Nat → α) {m a d c r : Nat}
    (hd : d ≤ m) (hr : c + r ≤ a) :
    entry3T z (array3T m a F) d c r = F d c r := by
  unfold array3T entry3T
  rw [fetch [] _ (show d < m + 1 by omega), fetch [] _ (show c < a + 1 by omega),
    fetch z _ (show r < a - c + 1 by omega)]

def combGrid : List (List Nat) := array2 29 29 comb

private theorem combGridEq {n i : Nat} (hn : n ≤ 29) (hi : i ≤ 29) :
    entry2 0 combGrid n i = comb n i :=
  getArray2 0 comb hn hi

def pow32400 : List Nat := (List.range 30).map fun n => 32400 ^ n

private theorem pow32400Eq {n : Nat} (hn : n ≤ 29) :
    pow32400.getD n 0 = 32400 ^ n := by
  rw [List.getD_eq_getElem?_getD, pow32400]
  exact fetch 0 (fun n => 32400 ^ n) (by omega)

def waysRow : Nat → List Nat
  | 0 => (List.range 30).map fun n => if n = 0 then 1 else 0
  | d + 1 =>
    let prev := waysRow d
    (List.range 30).map fun n => acc (fun i => prev.getD i 0 * layouts (n - i)) (n + 1)

private theorem waysRowEq (d : Nat) {n : Nat} (hn : n ≤ 29) :
    (waysRow d).getD n 0 = ways d n := by
  induction d generalizing n with
  | zero =>
    rw [List.getD_eq_getElem?_getD, waysRow, fetch 0 _ (show n < 30 by omega)]
    rfl
  | succ d ih =>
    rw [List.getD_eq_getElem?_getD, waysRow, fetch 0 _ (show n < 30 by omega), ways]
    exact acc_congr fun i hi => by rw [ih (by omega)]

def waysGrid : List (List Nat) := (List.range 10).map waysRow

private theorem waysGridEq {d n : Nat} (hd : d ≤ 9) (hn : n ≤ 29) :
    entry2 0 waysGrid d n = ways d n := by
  unfold waysGrid entry2
  rw [fetch [] waysRow (show d < 10 by omega), ← List.getD_eq_getElem?_getD]
  exact waysRowEq d hn

def signedGrid : List (List Int) :=
  array2 29 9 fun n d => diff (fun i => (entry2 0 waysGrid i n * fac n : Nat)) d

private theorem signedGridEq {n d : Nat} (hn : n ≤ 29) (hd : d ≤ 9) :
    entry2 0 signedGrid n d = signed n d := by
  rw [signedGrid, getArray2 0 _ hn hd, signed]
  exact diff_congr fun i hi => by rw [waysGridEq (by omega) hn]

def tailGrid : List (List (List Int)) :=
  array3T 9 29 fun d i l =>
    total (fun a => total (fun b =>
      if a + b ≤ 4 then
        ((entry2 0 combGrid i a * entry2 0 combGrid l b : Nat) : Int) *
          (entry2 0 signedGrid (l - b) d * (bill a b * 1020 ^ (4 - (a + b)) : Nat))
      else 0) (l + 1)) (i + 1)

private theorem tailGridEq {d i l : Nat} (hd : d ≤ 9) (hil : i + l ≤ 29) :
    entry3T 0 tailGrid d i l = tailVal d i l := by
  rw [tailGrid, getArray3T 0 _ hd hil, tailVal]
  refine total_congr fun a ha => total_congr fun b hb => ?_
  by_cases hab : a + b ≤ 4
  · rw [if_pos hab, headVal, if_pos hab, combGridEq (by omega) (by omega),
      combGridEq (by omega) (by omega), signedGridEq (by omega) hd]
  · rw [if_neg hab, headVal, if_neg hab, Int.mul_zero]

def readFast (k j d : Nat) : Nat × Nat :=
  if k = 0 ∧ j = 29 then book029.read 0 29 d else book8.read k j d

private theorem readFast_eq (k j d : Nat) : readFast k j d = book8.read k j d := by
  unfold readFast
  split
  · next h =>
    obtain ⟨rfl, rfl⟩ := h
    rw [Book.readEq 0 29 d book029 book029Ok, Book.readEq 0 29 d book8 bookOk]
  · rfl

def takeVal (t : Nat × Nat) (i : Nat) : Nat := t.2 / t.1 ^ i % t.1

def secondGrid : List (List (List Int)) :=
  array3T 4 29 fun z i l =>
    total (fun j =>
      ((entry2 0 combGrid l j * pow32400.getD (l - j) 0 : Nat) : Int) *
        total (fun d =>
          let t := readFast i j d
          total (fun a => (takeVal t a : Int) * entry3T 0 tailGrid (z + d) a (l - j))
            (i + j + 1)) 5) (l + 1)

private theorem secondGridEq {z i l : Nat} (hz : z ≤ 4) (hil : i + l ≤ 29) :
    entry3T 0 secondGrid z i l = second book8 z i l := by
  rw [secondGrid, getArray3T 0 _ hz hil, second]
  refine total_congr fun j hj => ?_
  rw [combGridEq (by omega) (by omega), pow32400Eq (by omega)]
  congr 1
  refine total_congr fun d hd => ?_
  dsimp only
  refine total_congr fun a ha => ?_
  rw [readFast_eq, tailGridEq (by omega) (by omega)]
  rfl

def fullGrid : List (List Int) :=
  array2T 29 fun k h =>
    total (fun j =>
      ((entry2 0 combGrid h j : Nat) : Int) *
        total (fun d =>
          let t := readFast k j d
          total (fun a =>
            ((takeVal t a * pow32400.getD (k + h - a) 0 : Nat) : Int) *
              entry3T 0 secondGrid d a (h - j)) (k + j + 1)) 5) (h + 1)

private theorem fullGridEq {k h : Nat} (hkh : k + h ≤ 29) :
    entry2 0 fullGrid k h = full book8 k h := by
  rw [fullGrid, getArray2T 0 _ hkh, full]
  refine total_congr fun j hj => ?_
  rw [combGridEq (by omega) (by omega)]
  congr 1
  refine total_congr fun d hd => ?_
  dsimp only
  refine total_congr fun a ha => ?_
  rw [readFast_eq, pow32400Eq (by omega), secondGridEq (by omega) (by omega)]
  rfl

def dpSecond (z i l : Nat) : Int :=
  if z ≤ 4 ∧ i + l ≤ 29 then entry3T 0 secondGrid z i l else second book8 z i l

theorem dpSecond_eq (z i l : Nat) : dpSecond z i l = second book8 z i l := by
  unfold dpSecond
  split
  · next h => exact secondGridEq h.1 h.2
  · rfl

def dpFull (k h : Nat) : Int :=
  if k + h ≤ 29 then entry2 0 fullGrid k h else full book8 k h

theorem dpFull_eq (k h : Nat) : dpFull k h = full book8 k h := by
  unfold dpFull
  split
  · next h => exact fullGridEq h
  · rfl

#print axioms dpSecond_eq
#print axioms dpFull_eq
end Alias29.FastEnd

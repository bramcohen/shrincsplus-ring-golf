import Uniform2752InteriorBandCore
import Mathlib
import Uniform2752InteriorBandEntryRow
import Uniform2752InteriorBandInitialMass

open scoped Classical
set_option autoImplicit false

/-! Read the concrete tail recurrence as the weighted distribution
of survivor counts. The two branches are exit and survival. -/
namespace Uniform2752InteriorBandCore
open Finset
noncomputable section
set_option maxHeartbeats 800000

theorem step_zero (v : List ℕ) (x y : ℕ) :
    (step v x y).getD 0 0 = v.getD 0 0 * x := by
  cases v
  · exact (Nat.zero_mul x).symm
  · rfl

theorem step_succ (v : List ℕ) (x y h : ℕ) :
    (step v x y).getD (h+1) 0 = v.getD (h+1) 0 * x + v.getD h 0 * y := by
  induction h generalizing v with
  | zero =>
    cases v with
    | nil => simp [step,List.getD_eq_getElem?_getD]
    | cons a v => cases v <;> rfl
  | succ h ih =>
    cases v with
    | nil => simp [step,List.getD_eq_getElem?_getD]
    | cons a v =>
      cases v with
      | nil => simp [step,List.getD_eq_getElem?_getD]
      | cons b v => exact ih (b::v)

variable {X Y : Type} [Fintype X] [Fintype Y]

def Profile (v : List ℕ) (count : X → ℕ) (mass : X → ℕ) : Prop :=
  ∀ h, (∑ a, if count a = h then mass a else 0) = v.getD h 0

theorem empty_profile : Profile [1] (fun _ : Unit => 0) (fun _ => 1) := by
  intro h
  cases h <;> simp [List.getD_eq_getElem?_getD]

theorem Profile.extend {v : List ℕ} {count mass : X → ℕ}
    (old : Profile v count mass) (survives : Y → Bool) (w : Y → ℕ)
    {x y : ℕ} (exit : (∑ b, if survives b then 0 else w b) = x)
    (stay : (∑ b, if survives b then w b else 0) = y) :
    Profile (step v x y) (fun p : X × Y => count p.1 + (survives p.2).toNat)
      (fun p => mass p.1 * w p.2) := by
  intro h
  rw [Fintype.sum_prod_type]
  cases h with
  | zero =>
    rw [step_zero,← old 0,← exit,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    cases e : survives b <;> simp [e,ite_mul]
  | succ h =>
    rw [step_succ,← old (h+1),← old h,← exit,← stay,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    cases e : survives b <;> simp [e,ite_mul]

#print axioms step_zero
#print axioms step_succ
#print axioms empty_profile
#print axioms Profile.extend
end

/-! One of sixteen four-turn words keeps an entering token.
An arrival on local day i has 2^(i+1) irrelevant bits. -/
noncomputable section
open Finset
set_option maxHeartbeats 800000

def stays (t : ℕ) (r : Fin 16) : Bool := decide (r.val < t)

theorem branch_counts : ∀ t : Fin 17,
    (∑ r : Fin 16, if stays t.val r then 0 else (1 : ℕ)) = 16-t.val ∧
    (∑ r : Fin 16, if stays t.val r then (1 : ℕ) else 0) = t.val := by
  decide +kernel

variable {X : Type} [Fintype X] {v : List ℕ} {count mass : X → ℕ}

theorem Profile.entering (old : Profile v count mass) :
    Profile (step v 15 1) (fun p : X × Fin 16 => count p.1 + (stays 1 p.2).toNat)
      (fun p => mass p.1 * 1) :=
  old.extend (stays 1) (fun _ => 1) (branch_counts 1).1 (branch_counts 1).2

def keep (i : Fin 4) : Fin 17 := ⟨2*2^i.val,by
  have small : 2^i.val ≤ 8 := Nat.pow_le_pow_right (by decide) (show i.val ≤ 3 by omega)
  omega⟩

theorem Profile.forced (old : Profile v count mass) (i : Fin 4) :
    Profile (step v (16-2*2^i.val) (2*2^i.val))
      (fun p : X × Fin 16 => count p.1 + (stays (keep i).val p.2).toNat)
      (fun p => mass p.1 * 1) :=
  old.extend (stays (keep i).val) (fun _ => 1) (branch_counts (keep i)).1 (branch_counts (keep i)).2

theorem Profile.extra (old : Profile v count mass) (S : Finset (Fin 4)) :
    Profile (step v (∑ i : ↥S, 16-(keep i.val).val) (∑ i : ↥S, (keep i.val).val))
      (fun p : X × (↥S × Fin 16) => count p.1 + (stays (keep p.2.1.val).val p.2.2).toNat)
      (fun p => mass p.1 * 1) := by
  refine old.extend (fun p : ↥S × Fin 16 => stays (keep p.1.val).val p.2)
    (fun _ => 1) ?_ ?_
  · rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => (branch_counts (keep i.val)).1
  · rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => (branch_counts (keep i.val)).2

#print axioms branch_counts
#print axioms Profile.entering
#print axioms Profile.forced
#print axioms Profile.extra
end

/-! The coefficient emitted by tailCell is exact at every admitted
nonzero survivor count when the divisibility test passes. -/
noncomputable section
open Finset
set_option maxHeartbeats 800000

def tailDiv (K : Consts) (T : TailIn) (forced c m : ℕ) :=
  16^(c+m+forced) * K.ratio^(c-T.k) * (2*K.b*K.u)^m * fact m

def tailNumerator (K : Consts) (T : TailIn) (forced c m h coeff : ℕ) :=
  K.mass / tailDiv K T forced c m * coeff * K.ratio^(h-T.l)

def forcedCount (T : TailIn) : ℕ := if T.force ≠ 0 then 1 else 0

def extraLimit (T : TailIn) : ℕ := if T.support ≠ 0 then 15 - forcedCount T else 1

theorem test_divides {K : Consts} {T : TailIn} {c m : ℕ} (checked : tailExact K T = true)
    (hc : c < min (T.before+1) 29) (hm : m < extraLimit T) (large : T.k ≤ c ∨ K.small ≤ m) :
    tailDiv K T (forcedCount T) c m ∣ K.mass := by
  change ((List.range (min (T.before+1) 29)).all fun a =>
    (List.range (extraLimit T)).all fun n =>
      !(T.k ≤ a ∨ K.small ≤ n) ||
        K.mass % tailDiv K T (forcedCount T) a n == 0) = true at checked
  have eq := List.all_eq_true.mp (List.all_eq_true.mp checked c (List.mem_range.mpr hc))
    m (List.mem_range.mpr hm)
  exact Nat.dvd_of_mod_eq_zero (by simpa [large] using eq)

theorem fact_eq (m : ℕ) : fact m = m.factorial := by
  induction m with
  | zero => rfl
  | succ n ih => rw [fact,Nat.factorial_succ,ih]

theorem tail_ratio {K : Consts} {T : TailIn} {f c m : ℕ}
    (pos : 0 < K.mass) (exactDiv : tailDiv K T f c m ∣ K.mass) (h coeff : ℕ) :
    (tailNumerator K T f c m h coeff : ℚ) / K.mass =
      (coeff : ℚ) * K.ratio^(h-T.l) / tailDiv K T f c m := by
  have den : 0 < tailDiv K T f c m  := by
    by_contra! bad
    have zero := Nat.eq_zero_of_le_zero bad
    rw [zero,zero_dvd_iff] at exactDiv
    exact pos.ne' exactDiv
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast (show tailNumerator K T f c m h coeff * tailDiv K T f c m =
      coeff * K.ratio^(h-T.l) * K.mass by
    unfold tailNumerator
    calc
      _ = coeff * K.ratio^(h-T.l) *
          (K.mass / tailDiv K T f c m * tailDiv K T f c m) := by ring
      _ = _ := by rw [Nat.div_mul_cancel exactDiv])

theorem cell_mem {K : Consts} {T : TailIn} {f c m h : ℕ} {v : List ℕ}
    (large : T.k ≤ c ∨ K.small ≤ m) (after : h ≤ T.after)
    (nonzero : v.getD h 0 ≠ 0) (hi : c+m+f-h ≤ T.hi) :
    (min c T.k,min h T.l,(if T.lo = 0 ∨ T.lo < c+m+f-h then 1 else 0),
      [(m,tailNumerator K T f c m h (v.getD h 0))]) ∈ tailCell K T f c m v := by
  have len : h < v.length := by
    by_contra! bad
    exact nonzero (by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none bad])
  have take : h < (v.take (T.after+1)).length := by rw [List.length_take]; omega
  have atH : (v.take (T.after+1))[h]? = some (v.getD h 0) := by
    rw [List.getElem?_eq_getElem take,List.getElem_take,List.getD_eq_getElem _ _ len]
  rw [tailCell,if_pos large]
  refine List.mem_filterMap.mpr ⟨(v.getD h 0,h),?_,?_⟩
  · simpa [List.mem_zipIdx_iff_getElem?] using atH
  · exact if_pos ⟨nonzero,hi⟩

#print axioms test_divides
#print axioms fact_eq
#print axioms tail_ratio
#print axioms cell_mem
end
/-! Keep list multiplicities when different entering counts and
survivor counts compress to the same row key. -/
noncomputable section
open Finset Uniform2752InteriorBandMatrix
set_option maxHeartbeats 800000

def rowBill (L : TailRow → ℚ) (xs : List TailRow) := (xs.map L).sum

def enumerateRows (P : List ℕ → List ℕ) (R : ℕ → List ℕ → List TailRow)
    (v : List ℕ) (n : ℕ) :=
  (List.range n).foldl (fun (a : List TailRow × List ℕ) i => (a.1 ++ R i a.2,P a.2)) ([],v)

theorem enumerate_bill (L : TailRow → ℚ) (P : List ℕ → List ℕ)
    (R : ℕ → List ℕ → List TailRow) (v : List ℕ) (n : ℕ) :
    rowBill L (enumerateRows P R v n).1 = ∑ i ∈ range n, rowBill L (R i (P^[i] v)) ∧
    (enumerateRows P R v n).2 = P^[n] v := by
  induction n with
  | zero => simp [enumerateRows,rowBill]
  | succ n ih =>
    have stepEq : enumerateRows P R v (n+1) =
        ((enumerateRows P R v n).1 ++ R n (enumerateRows P R v n).2,
          P (enumerateRows P R v n).2) := by
      unfold enumerateRows
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [stepEq,sum_range_succ,Function.iterate_succ_apply',ih.2]
    refine ⟨?_,rfl⟩
    rw [← ih.1]
    simp only [rowBill,List.map_append,List.sum_append]

def enteringStep (v : List ℕ) := step v 15 1

def extraStep (T : TailIn) (v : List ℕ) :=
  let z := (List.range 4).foldl (fun s i => if T.support.testBit i then s + 2*2^i else s) 0
  step v (16 * (List.range 4).countP (fun i => T.support.testBit i) - z) z

def forcedPoly (T : TailIn) :=
  if T.force ≠ 0 then step [1] (16-2*2^(T.force-1)) (2*2^(T.force-1)) else [1]

theorem tail_bill (K : Consts) (T : TailIn) (L : TailRow → ℚ) :
    rowBill L (tail K T) =
      ∑ c ∈ range (min (T.before+1) 29), ∑ m ∈ range (extraLimit T),
        rowBill L (tailCell K T (forcedCount T) c m
          ((extraStep T)^[m] (enteringStep^[c] (forcedPoly T)))) := by
  let R := tailCell K T (forcedCount T)
  let inner := fun c v => (enumerateRows (extraStep T) (R c) v (extraLimit T)).1
  exact (enumerate_bill L enteringStep inner (forcedPoly T) (min (T.before+1) 29)).1.trans
    (sum_congr rfl fun c _ => (enumerate_bill L (extraStep T) (R c)
      (enteringStep^[c] (forcedPoly T)) (extraLimit T)).1)

#print axioms enumerate_bill
#print axioms tail_bill
end

noncomputable section
open Finset Uniform2752InteriorBandMatrix
set_option maxHeartbeats 800000

theorem indexed_bill (L : TailRow → ℚ) (emit : ℕ × ℕ → Option TailRow)
    (v : List ℕ) (s : ℕ) :
    rowBill L ((v.zipIdx s).filterMap emit) =
      ∑ i ∈ range v.length, (emit (v.getD i 0,s+i)).elim 0 L := by
  induction v generalizing s with
  | nil => simp [rowBill]
  | cons a v ih =>
    rw [List.length_cons,sum_range_succ',add_comm,List.zipIdx_cons,List.filterMap_cons]
    have same : ∀ i : ℕ, s+(i+1) = s+1+i := by intro i; omega
    simp only [same,Nat.add_zero,List.getD_eq_getElem?_getD,List.getElem?_cons_succ,
      List.getElem?_cons_zero,Option.getD_some]
    have t := ih (s+1)
    simp only [List.getD_eq_getElem?_getD] at t
    rw [← t]
    cases emit (a,s) <;> simp [rowBill]

def emitRow (K : Consts) (T : TailIn) (f c m : ℕ) (p : ℕ × ℕ) : Option TailRow :=
  let d := c+m+f-p.2
  if p.1 ≠ 0 ∧ d ≤ T.hi then
    some (min c T.k,min p.2 T.l,(if T.lo = 0 ∨ T.lo < d then 1 else 0),
      [(m,tailNumerator K T f c m p.2 p.1)])
  else none

theorem cell_bill (K : Consts) (T : TailIn) (f c m : ℕ) (v : List ℕ) (L : TailRow → ℚ) :
    rowBill L (tailCell K T f c m v) =
      if T.k ≤ c ∨ K.small ≤ m then
        ∑ h ∈ range (min (T.after+1) v.length), (emitRow K T f c m (v.getD h 0,h)).elim 0 L
      else 0 := by
  by_cases large : T.k ≤ c ∨ K.small ≤ m
  · rw [if_pos large,tailCell,if_pos large]
    refine (indexed_bill L (emitRow K T f c m) (v.take (T.after+1)) 0).trans ?_
    rw [List.length_take]
    refine sum_congr rfl fun h hh => ?_
    have lt := mem_range.mp hh
    have hv : h < v.length := by omega
    have ht : h < (v.take (T.after+1)).length := by rwa [List.length_take]
    rw [Nat.zero_add,List.getD_eq_getElem _ _ ht,List.getElem_take,List.getD_eq_getElem _ _ hv]
  · simp [large,tailCell,rowBill]

#print axioms indexed_bill
#print axioms cell_bill
end
end Uniform2752InteriorBandCore

/-! The tail allowance covers a partition of the word probabilities.
Both sides use the same mask total. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
noncomputable section
set_option maxHeartbeats 800000

open Bands.Boundary

def splitSide {α : Type} [Fintype α] (side : α → Bool) (w : α → ℚ) : Pair :=
  ⟨∑ x, if side x then 0 else w x, ∑ x, if side x then w x else 0⟩

theorem split_total {α : Type} [Fintype α] (side : α → Bool) (w : α → ℚ) :
    (splitSide side w).left + (splitSide side w).right = ∑ x, w x := by
  simp only [splitSide, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases h : side x <;> simp

theorem tail_fits {α : Type} [Fintype α] {core : Pair} {a : Allowance}
    (side : α → Bool) (mass cost : α → ℚ)
    (nn : ∀ x, 0 ≤ mass x) (cn : ∀ x, 0 ≤ cost x)
    (law : ∑ x, mass x ≤ 1) (cap : ∀ x, cost x ≤ a.tail)
    (tail0 : 0 ≤ a.tail) (left : core.left ≤ a.left) (right : core.right ≤ a.right) :
    let p := splitSide side (fun x => mass x * cost x)
    Fits ⟨core.left+p.left,core.right+p.right⟩ a := by
  let w := fun x => mass x * cost x
  have nw : ∀ x, 0 ≤ w x := fun x => mul_nonneg (nn x) (cn x)
  have lc : 0 ≤ (splitSide side w).left :=
    sum_nonneg fun x _ => by split <;> first | exact le_rfl | exact nw x
  have rc : 0 ≤ (splitSide side w).right :=
    sum_nonneg fun x _ => by split <;> first | exact le_rfl | exact nw x
  have total : (splitSide side w).left + (splitSide side w).right ≤ a.tail := by
    rw [split_total]
    calc
      _ ≤ ∑ x, mass x * a.tail := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (cap x) (nn x)
      _ ≤ a.tail := by rw [← sum_mul]; exact mul_le_of_le_one_left tail0 law
  change Fits ⟨core.left+(splitSide side w).left,core.right+(splitSide side w).right⟩ a
  constructor <;> dsimp only <;> linarith

theorem center_sum (q u c : ℕ) :
    ∑ _ ∈ powersetCard c (univ : Finset (Fin q)), ((u-1 : ℕ) : ℚ)^(q-c) =
      (binomial u q c : ℚ) := by
  simp [binomial,card_powersetCard]

#print axioms split_total
#print axioms tail_fits
#print axioms center_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

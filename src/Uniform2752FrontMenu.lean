import Uniform2752InteriorBandSieveExtraGroup

namespace Uniform2752FrontMenu
open Uniform2752InteriorBandSieveExtraGroup
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveGroup
set_option autoImplicit false

abbrev Menu := List (Nat × Nat × Int)
abbrev Row := Menu × Nat
def value (q r i l : Nat) (M : Menu) := (mxOf q r i M).getD l 0
def total (f : Menu → Nat) (L : List Row) :=
  (L.map fun p => p.2 * f p.1).sum
def addRow (x : Row) : List Row → List Row
  | [] => [x]
  | y :: ys => if x.1 = y.1 then (y.1,x.2+y.2) :: ys else y :: addRow x ys

theorem add_total (f : Menu → Nat) (x : Row) (L : List Row) :
    total f (addRow x L) = x.2 * f x.1 + total f L := by
  induction L with
  | nil => simp [total, addRow]
  | cons y ys ih =>
    rw [addRow]
    split
    · rename_i he
      simp only [total, List.map_cons, List.sum_cons, he, Nat.add_mul, Nat.add_assoc]
    · simp only [total, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, Nat.add_left_comm]

theorem gather_total (f : Menu → Nat) (L : List Row) :
    total f (L.foldr addRow []) = total f L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, add_total, ih]
    simp only [total, List.map_cons, List.sum_cons]

def arrivals (caps : List Nat) (i col : Nat) : List Row :=
  (binKeys.filter fun k => k.2.1.length == i && k.2.2.2.1 == col).map fun k =>
    (menuOf caps k, k.2.2.2.2 * k.2.2.1)

theorem extra_gather (q r : Nat) (caps : List Nat) (i h col : Nat) (trim : Menu → Menu)
    (eq : ∀ M, value q r i (h-i) (trim M) = value q r i (h-i) M) :
    extraRef q r caps i h col = if i ≤ h then
      total (value q r i (h-i)) (((arrivals caps i col).map
        (fun x => (trim x.1,x.2))).foldr addRow []) else 0 := by
  rw [gather_total]
  by_cases hi : i ≤ h
  · simp only [extraRef, if_pos hi, total, arrivals, List.map_map, Function.comp_def, eq]
    rfl
  · simp only [extraRef, if_neg hi]
    generalize List.filter _ binKeys = L
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.map_cons, List.sum_cons, ih, Nat.zero_add]

theorem value_le (q r i l B : Nat) (M : Menu) (hl : l < CUT+1-i) :
    value q r i l M ≤ B ↔
      ∀ x ∈ M, (terms q r i x.1 x.2.1 x.2.2).getD l 0 ≤ B := by
  rw [value, mxOf_getD, if_pos hl, foldl_max_le]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Nat.zero_le, true_and]

theorem value_trim (q r i l : Nat) (M N : Menu)
    (sub : ∀ x ∈ N, x ∈ M)
    (cap : ∀ x ∈ M, (terms q r i x.1 x.2.1 x.2.2).getD l 0 ≤ value q r i l N) :
    value q r i l N = value q r i l M := by
  by_cases hl : l < CUT+1-i
  · apply Nat.le_antisymm
    · apply (value_le q r i l _ N hl).mpr
      exact fun x hx => (value_le q r i l _ M hl).mp (Nat.le_refl _) x (sub x hx)
    · exact (value_le q r i l _ M hl).mpr cap
  · simp only [value, mxOf_getD, if_neg hl]

#print axioms add_total
#print axioms gather_total
#print axioms extra_gather
#print axioms value_le
#print axioms value_trim

end Uniform2752FrontMenu

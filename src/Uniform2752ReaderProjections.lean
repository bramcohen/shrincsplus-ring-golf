import Uniform2752ReaderIncidence

/-! Exact discarded-bit injections for ordinary, owner, guard and
linked-tip output tests. Only the quotient of the reduced limb is
retained. The other coordinates are independent of its residue. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open Uniform2754.Menu (Answer)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

def projection (n d : ℕ) (w : Answer) : ℕ :=
  w.val % 2^n + (w.val / 2^128 % 2^64 % d) * 2^n

def FitsRow (j : Fin 14) (p : Answer → Prop) : Prop :=
  ((univ.filter p).card : ℚ) ≤ 2^256 * physicalCap j

theorem FitsRow.subset {j : Fin 14} {p q : Answer → Prop}
    (h : FitsRow j p) (sub : ∀ w, q w → p w) : FitsRow j q :=
  (Nat.cast_le.mpr (card_le_card (fun w hw => mem_filter.mpr ⟨mem_univ w, sub w (mem_filter.mp hw).2⟩))).trans h

theorem FitsRow.empty (j : Fin 14) : FitsRow j (fun _ => False) := by
  have nn : ∀ i : Fin 14, 0 ≤ physicalCap i := by decide +kernel
  unfold FitsRow
  simp only [filter_false, card_empty, Nat.cast_zero]
  exact mul_nonneg (by positivity) (nn j)

theorem FitsRow.inject {Y : Type} [Fintype Y] {j : Fin 14}
    (p : Answer → Prop) (f : Answer → Y)
    (inj : ∀ x y, p x → p y → f x = f y → x = y)
    (size : (Fintype.card Y : ℚ) ≤ 2^256 * physicalCap j) : FitsRow j p := by
  have h := Finset.card_le_card_of_injOn (s := univ.filter p) (t := univ) f
    (fun _ _ => mem_univ _) (fun x hx y hy => inj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  rw [card_univ] at h
  exact (Nat.cast_le.mpr h).trans size

theorem ordinary_fits (y : ℕ) : FitsRow 2 (fun w => projection 121 131 w = y) := by
  let f : Answer → Fin (2^64) × Fin 128 × Fin ((2^64+130)/131) := fun w =>
    (⟨w.val / 2^192, by have := w.isLt; omega⟩,
     ⟨w.val / 2^121 % 128, by omega⟩,
     ⟨w.val / 2^128 % 2^64 / 131, by omega⟩)
  refine FitsRow.inject _ f ?_ ?_
  · intro x z hx hz e
    simp only [projection, f, Prod.mk.injEq, Fin.mk.injEq] at hx hz e
    apply Fin.ext
    omega
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    decide +kernel

theorem owner_fits (y : ℕ) : FitsRow 3 (fun w => projection 120 131 w = y) := by
  let f : Answer → Fin (2^64) × Fin 256 × Fin ((2^64+130)/131) := fun w =>
    (⟨w.val / 2^192, by have := w.isLt; omega⟩,
     ⟨w.val / 2^120 % 256, by omega⟩,
     ⟨w.val / 2^128 % 2^64 / 131, by omega⟩)
  refine FitsRow.inject _ f ?_ ?_
  · intro x z hx hz e
    simp only [projection, f, Prod.mk.injEq, Fin.mk.injEq] at hx hz e
    apply Fin.ext
    omega
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    decide +kernel

theorem doubleTip_fits (y : ℕ) : FitsRow 12 (fun w => projection 119 131 w = y) := by
  let f : Answer → Fin (2^64) × Fin 512 × Fin ((2^64+130)/131) := fun w =>
    (⟨w.val / 2^192, by have := w.isLt; omega⟩,
     ⟨w.val / 2^119 % 512, by omega⟩,
     ⟨w.val / 2^128 % 2^64 / 131, by omega⟩)
  refine FitsRow.inject _ f ?_ ?_
  · intro x z hx hz e
    simp only [projection, f, Prod.mk.injEq, Fin.mk.injEq] at hx hz e
    apply Fin.ext
    omega
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    decide +kernel

theorem guardWord_fits (y : ℕ) : FitsRow 7 (fun w => projection 121 135 w = y) := by
  let f : Answer → Fin (2^64) × Fin 128 × Fin ((2^64+134)/135) := fun w =>
    (⟨w.val / 2^192, by have := w.isLt; omega⟩,
     ⟨w.val / 2^121 % 128, by omega⟩,
     ⟨w.val / 2^128 % 2^64 / 135, by omega⟩)
  refine FitsRow.inject _ f ?_ ?_
  · intro x z hx hz e
    simp only [projection, f, Prod.mk.injEq, Fin.mk.injEq] at hx hz e
    apply Fin.ext
    omega
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    decide +kernel

end
end Uniform2754.Compiler.Tape.ReaderService

import Uniform2752InteriorFoldLaw
import Alias29ContactsBits
import Mathlib

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 8000

/-! Independent turn intervals. Restrict a uniform tape along an
injection, discard its unused bits, and split the selected bits
into a dependent family of words. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 800000

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem avg_transport (e : X ≃ Y) (g : Y → ℚ) :
    avg (fun x => g (e x)) = avg g := by
  simpa only [Equiv.apply_symm_apply] using avg_equiv e (fun x => g (e x))

private theorem avg_restrict_with [eqX : DecidableEq X] [eqY : DecidableEq Y] {V : Type} [Fintype V] [Nonempty V]
    (f : X → Y) (inj : Function.Injective f) (g : (X → V) → ℚ) :
    avg (fun b : Y → V => g (fun x => b (f x))) = avg g := by
  let P := fun y => y ∈ Set.range f
  let U := { y // ¬P y }
  let e : X ⊕ U ≃ Y :=
    (Equiv.sumCongr (Equiv.ofInjective f inj) (Equiv.refl U)).trans (Equiv.sumCompl P)
  let splitTape : (Y → V) ≃ (X → V) × (U → V) :=
    (e.symm.arrowCongr (Equiv.refl V)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  exact (avg_transport splitTape (fun z => g z.1)).trans (avg_fst g)

theorem avg_restrict {V : Type} [Fintype V] [Nonempty V]
    (f : X → Y) (inj : Function.Injective f) (g : (X → V) → ℚ) :
    avg (fun b : Y → V => g (fun x => b (f x))) = avg g :=
  avg_restrict_with (X := X) (Y := Y)
    (eqX := fun a b => Classical.propDecidable (a = b))
    (eqY := fun a b => Classical.propDecidable (a = b)) f inj g

variable {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]

private theorem avg_factors_with [eqI : DecidableEq I] (w : ∀ i, B i → ℚ) :
    avg (fun x : ∀ i, B i => ∏ i, w i (x i)) = ∏ i, avg (w i) := by
  unfold avg
  rw [← Fintype.prod_sum (κ := B) w, Fintype.card_pi (α := B),
    Nat.cast_prod, prod_div_distrib]

theorem avg_factors (w : ∀ i, B i → ℚ) :
    avg (fun x : ∀ i, B i => ∏ i, w i (x i)) = ∏ i, avg (w i) :=
  avg_factors_with (I := I) (eqI := fun a b => Classical.propDecidable (a = b)) w

def wordsEquiv (n : I → ℕ) : ((Σ i, Fin (n i)) → Bool) ≃ (∀ i, Bits (n i)) where
  toFun b i j := b ⟨i,j⟩
  invFun w x := w x.1 x.2
  left_inv _ := rfl
  right_inv _ := rfl

private theorem avg_intervals_with [eqY : DecidableEq Y] (n : I → ℕ) (site : (Σ i, Fin (n i)) → Y)
    (inj : Function.Injective site) (w : ∀ i, Bits (n i) → ℚ) :
    avg (fun b : Y → Bool => ∏ i, w i (fun j => b (site ⟨i,j⟩))) = ∏ i, avg (w i) := by
  let g := fun x : ∀ i, Bits (n i) => ∏ i, w i (x i)
  exact (avg_restrict_with site inj (fun b => g (wordsEquiv n b))).trans
    ((avg_transport (wordsEquiv n) g).trans (avg_factors w))

theorem avg_intervals (n : I → ℕ) (site : (Σ i, Fin (n i)) → Y)
    (inj : Function.Injective site) (w : ∀ i, Bits (n i) → ℚ) :
    avg (fun b : Y → Bool => ∏ i, w i (fun j => b (site ⟨i,j⟩))) = ∏ i, avg (w i) :=
  avg_intervals_with (Y := Y) (eqY := fun a b => Classical.propDecidable (a = b))
    n site inj w

theorem avg_prescribed {n : ℕ} (b : Bits n) :
    avg (fun w => if w = b then (1 : ℚ) else 0) = 1 / 2^n := by
  simp [avg]

theorem avg_endpoint (x n y : ℕ) :
    avg (fun w => if endpoint x n w = y then (1 : ℚ) else 0) =
      ((fiber x n y).card : ℚ) / 2^n := by
  rw [avg,bitCount,← sum_filter]
  simp [fiber]

#print axioms avg_transport
#print axioms avg_restrict
#print axioms avg_factors
#print axioms avg_intervals
#print axioms avg_prescribed
#print axioms avg_endpoint
end

/-! Turn intervals for one fixed history. Different labels use
different coordinates. Adjacent intervals of one label may touch. -/
noncomputable section
open Finset Contacts Paths Batch

variable {I Λ : Type} [Fintype I] [Fintype Λ] {T : ℕ}

structure Intervals (I Λ : Type) (T : ℕ) where
  label : I → Λ
  start : I → ℕ
  len : I → ℕ
  stop : ∀ i, start i + len i ≤ T
  sep : ∀ i j, i ≠ j → label i = label j →
    start i + len i ≤ start j ∨ start j + len j ≤ start i

namespace Intervals
variable (D : Intervals I Λ T)

def slot (a : Σ i, Fin (D.len i)) : Λ × Fin T :=
  (D.label a.1,⟨D.start a.1 + a.2.val, (Nat.add_lt_add_left a.2.isLt _).trans_le (D.stop _)⟩)

theorem injective : Function.Injective D.slot := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have same : D.label i = D.label j := congrArg Prod.fst eq
  have date : D.start i + x.val = D.start j + y.val :=
    congrArg (fun a : Λ × Fin T => a.2.val) eq
  have ij : i = j := by
    by_contra ne
    rcases D.sep i j ne same with h|h <;> omega
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext (Nat.add_left_cancel date))

theorem factors (w : ∀ i, Bits (D.len i) → ℚ) :
    avg (fun b : Λ → Bits T => ∏ i, w i (fun j =>
      b (D.label i) ⟨D.start i + j.val,(Nat.add_lt_add_left j.isLt _).trans_le (D.stop i)⟩)) =
      ∏ i, avg (w i) := by
  let e : (Λ → Bits T) ≃ (Λ × Fin T → Bool) :=
    ⟨Function.uncurry, Function.curry, fun _ => rfl, fun _ => rfl⟩
  exact (avg_transport e (fun b => ∏ i, w i (fun j => b (D.slot ⟨i,j⟩)))).trans
    (avg_intervals_with D.len D.slot D.injective w)

#print axioms injective
#print axioms factors
end Intervals
end

/-! The target digit is shared by all tests within a block. Different
blocks use different coordinates even if a helper label recurs. -/
noncomputable section
open Finset Contacts Paths Batch
set_option maxHeartbeats 800000

abbrev Digit (i : Fin 11) := Fin (Paths.radix i.val)

def byBlock (q : ℕ) : (Fin q → Vector11) ≃ (∀ i, Fin q → Digit i) where
  toFun a i l := a l i
  invFun a l i := a i l
  left_inv _ := rfl
  right_inv _ := rfl

variable {q : ℕ} {T : Fin 11 → Type} [∀ i, Fintype (T i)]

theorem vector_law (label : ∀ i, T i → Fin q) (inj : ∀ i, Function.Injective (label i))
    (test : ∀ i, Digit i → (T i → Digit i) → ℚ) :
    avg (fun a : Fin q → Vector11 => avg (fun r : Vector11 =>
      ∏ i, test i (r i) (fun x => a (label i x) i))) =
    ∏ i, avg (fun v : T i → Digit i => avg (fun t => test i t v)) := by
  let g := fun (i : Fin 11) (v : T i → Digit i) => avg (fun t => test i t v)
  let f := fun (i : Fin 11) (u : Fin q → Digit i) => g i (fun x => u (label i x))
  have per (a : Fin q → Vector11) : avg (fun r : Vector11 =>
      ∏ i, test i (r i) (fun x => a (label i x) i)) = ∏ i, f i (byBlock q a i) :=
    avg_factors_with (B := Digit) (fun i t => test i t (fun x => a (label i x) i))
  simp_rw [per]
  refine (avg_transport (byBlock q) (fun z => ∏ i, f i (z i))).trans ((avg_factors_with (B := fun i => Fin q → Digit i) f).trans ?_)
  refine prod_congr rfl fun i _ => ?_
  haveI : Nonempty (Digit i) := ⟨⟨0,(Paths.limits i.val).1⟩⟩
  exact avg_restrict_with (label i) (inj i) (g i)

#print axioms vector_law
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law

/-! Isolate the vector coordinates of the whole ticket draw.
After fixing cores, terminal columns and remaining bits, the
helper injections can be chosen separately for each block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
open Finset Contacts PhysicalRanks Paths Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 1000000

abbrev NonVector (k : Fin 3) := Core k × Column × Event.Other k

def splitVector (k : Fin 3) : Ticket ≃ NonVector k × Vector11 :=
  (draw k).trans
    ⟨fun z => ((z.1,z.2.2),z.2.1),fun z => (z.1.1,z.2,z.1.2),fun _ => rfl,fun _ => rfl⟩

abbrev Outside (k : Fin 3) (q : ℕ) := (Fin q → NonVector k) × NonVector k
abbrev Inside (q : ℕ) := (Fin q → Vector11) × Vector11

def splitAll (k : Fin 3) (q : ℕ) : Bucket q × Ticket ≃ Outside k q × Inside q where
  toFun p := ((fun l => (splitVector k (p.1 l)).1,(splitVector k p.2).1),
    (fun l => (splitVector k (p.1 l)).2,(splitVector k p.2).2))
  invFun z := (fun l => (splitVector k).symm (z.1.1 l,z.2.1 l),
    (splitVector k).symm (z.1.2,z.2.2))
  left_inv p := by simp
  right_inv z := by simp

variable {q : ℕ} {k : Fin 3}

theorem ticket_split (k : Fin 3) (g : Bucket q → Ticket → ℚ) :
    avg (fun a => avg (g a)) = avg (fun o : Outside k q =>
      avg (fun a : Fin q → Vector11 => avg (fun r : Vector11 =>
        Function.uncurry g ((splitAll k q).symm (o,a,r))))) := by
  refine (avg_prod (Function.uncurry g)).symm.trans ?_
  rw [avg_equiv (splitAll k q),avg_prod]
  exact congrArg avg (funext fun o => avg_prod _)

theorem avg_times {X : Type} [Fintype X] (g : X → ℚ) (c : ℚ) :
    avg (fun x => g x * c) = avg g * c := by
  unfold avg
  rw [← sum_mul,div_mul_eq_mul_div]

theorem vector_bound {T : Fin 11 → Type} [∀ i, Fintype (T i)]
    (label : Outside k q → ∀ i, T i → Fin q)
    (inj : ∀ o i, Function.Injective (label o i))
    (test : ∀ i, Digit i → (T i → Digit i) → ℚ)
    (g : Bucket q → Ticket → ℚ) (rest : Outside k q → ℚ)
    (hit : ∀ o a r, Function.uncurry g ((splitAll k q).symm (o,a,r)) ≤
      (∏ i, test i (r i) (fun x => a (label o i x) i)) * rest o) :
    avg (fun a => avg (g a)) ≤ avg rest *
      ∏ i, avg (fun v : T i → Digit i => avg (fun t => test i t v)) := by
  rw [ticket_split k,← avg_times]
  refine avg_mono fun o => ?_
  have h := avg_mono fun a => avg_mono (hit o a)
  simp_rw [avg_times] at h
  rw [vector_law (label o) (inj o) test,mul_comm _ (rest o)] at h
  exact h

#print axioms ticket_split
#print axioms avg_times
#print axioms vector_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law

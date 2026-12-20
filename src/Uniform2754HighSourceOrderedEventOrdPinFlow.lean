import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Rat.Star
import Mathlib.Tactic.Linarith
/-! Real-valued disjoint union convolution for normalized forest charges.
The ring construction follows OrdConv (clyde-highdeep). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
noncomputable section

/-- A set function. -/
@[ext] structure PinFlow (α : Type) where
  /-- The value on a set. -/
  coeff : Finset α → ℝ

namespace PinFlow
variable {α : Type} [DecidableEq α]

instance : Zero (PinFlow α) := ⟨⟨fun _ => 0⟩⟩
instance : One (PinFlow α) := ⟨⟨fun A => if A = ∅ then 1 else 0⟩⟩
instance : Add (PinFlow α) := ⟨fun f g => ⟨fun A => f.coeff A + g.coeff A⟩⟩
instance : Neg (PinFlow α) := ⟨fun f => ⟨fun A => - f.coeff A⟩⟩
instance : Mul (PinFlow α) :=
  ⟨fun f g => ⟨fun A => ∑ B ∈ A.powerset, f.coeff B * g.coeff (A \ B)⟩⟩

theorem mul_comm' (f g : PinFlow α) : f * g = g * f := by
  apply PinFlow.ext
  funext A
  show ∑ B ∈ A.powerset, f.coeff B * g.coeff (A \ B) =
    ∑ B ∈ A.powerset, g.coeff B * f.coeff (A \ B)
  refine Finset.sum_bij' (fun B _ => A \ B) (fun B _ => A \ B) ?_ ?_ ?_ ?_ ?_
  · intro B _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro B _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro B hB
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB)
  · intro B hB
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB)
  · intro B hB
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB)]
    exact mul_comm _ _

theorem one_mul' (f : PinFlow α) : 1 * f = f := by
  apply PinFlow.ext
  funext A
  show ∑ B ∈ A.powerset, (if B = ∅ then (1 : ℝ) else 0) * f.coeff (A \ B) = f.coeff A
  rw [Finset.sum_eq_single ∅]
  · rw [if_pos rfl, one_mul, Finset.sdiff_empty]
  · intro B _ hB
    rw [if_neg hB, zero_mul]
  · intro h
    exact absurd (Finset.empty_mem_powerset A) h

theorem left_distrib' (f g k : PinFlow α) : f * (g + k) = f * g + f * k := by
  apply PinFlow.ext
  funext A
  show ∑ B ∈ A.powerset, f.coeff B * (g.coeff (A \ B) + k.coeff (A \ B)) =
    ∑ B ∈ A.powerset, f.coeff B * g.coeff (A \ B) + ∑ B ∈ A.powerset, f.coeff B * k.coeff (A \ B)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun B _ => mul_add _ _ _

theorem mul_assoc' (f g k : PinFlow α) : f * g * k = f * (g * k) := by
  apply PinFlow.ext
  funext A
  show ∑ B ∈ A.powerset, (∑ C ∈ B.powerset, f.coeff C * g.coeff (B \ C)) * k.coeff (A \ B) =
    ∑ C ∈ A.powerset, f.coeff C * ∑ E ∈ (A \ C).powerset, g.coeff E * k.coeff ((A \ C) \ E)
  have e1 : ∑ B ∈ A.powerset, (∑ C ∈ B.powerset, f.coeff C * g.coeff (B \ C)) * k.coeff (A \ B) =
      ∑ x ∈ A.powerset.sigma (fun B => B.powerset),
        f.coeff x.2 * g.coeff (x.1 \ x.2) * k.coeff (A \ x.1) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun B _ => by rw [Finset.sum_mul]
  have e2 : ∑ C ∈ A.powerset, f.coeff C *
        ∑ E ∈ (A \ C).powerset, g.coeff E * k.coeff ((A \ C) \ E) =
      ∑ x ∈ A.powerset.sigma (fun C => (A \ C).powerset),
        f.coeff x.1 * (g.coeff x.2 * k.coeff ((A \ x.1) \ x.2)) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun C _ => by rw [Finset.mul_sum]
  rw [e1, e2]
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1 \ x.2⟩) (fun x _ => ⟨x.1 ∪ x.2, x.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B, C⟩ hx
    obtain ⟨hB, hC⟩ := Finset.mem_sigma.mp hx
    have hB' : B ⊆ A := Finset.mem_powerset.mp hB
    have hC' : C ⊆ B := Finset.mem_powerset.mp hC
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (hC'.trans hB'),
      Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hB' (Finset.Subset.refl C))⟩
  · rintro ⟨C, E⟩ hx
    obtain ⟨hC, hE⟩ := Finset.mem_sigma.mp hx
    have hC' : C ⊆ A := Finset.mem_powerset.mp hC
    have hE' : E ⊆ A \ C := Finset.mem_powerset.mp hE
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset hC' (hE'.trans Finset.sdiff_subset)),
      Finset.mem_powerset.mpr Finset.subset_union_left⟩
  · rintro ⟨B, C⟩ hx
    obtain ⟨_, hC⟩ := Finset.mem_sigma.mp hx
    have hC' : C ⊆ B := Finset.mem_powerset.mp hC
    exact Sigma.ext (Finset.union_sdiff_of_subset hC') HEq.rfl
  · rintro ⟨C, E⟩ hx
    obtain ⟨_, hE⟩ := Finset.mem_sigma.mp hx
    have hE' : E ⊆ A \ C := Finset.mem_powerset.mp hE
    have hd : Disjoint C E := Finset.disjoint_of_subset_right hE' Finset.disjoint_sdiff
    exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hd))
  · rintro ⟨B, C⟩ hx
    obtain ⟨hB, hC⟩ := Finset.mem_sigma.mp hx
    have hB' : B ⊆ A := Finset.mem_powerset.mp hB
    have hC' : C ⊆ B := Finset.mem_powerset.mp hC
    have e : (A \ C) \ (B \ C) = A \ B := by
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hA, hpC⟩, hn⟩
        exact ⟨hA, fun hpB => hn ⟨hpB, hpC⟩⟩
      · rintro ⟨hA, hpB⟩
        exact ⟨⟨hA, fun hpC => hpB (hC' hpC)⟩, fun h => hpB h.1⟩
    show f.coeff C * g.coeff (B \ C) * k.coeff (A \ B) =
      f.coeff C * (g.coeff (B \ C) * k.coeff ((A \ C) \ (B \ C)))
    rw [e, mul_assoc]

instance : CommRing (PinFlow α) :=
  CommRing.ofMinimalAxioms
    (fun f g k => PinFlow.ext (funext fun A => add_assoc (f.coeff A) (g.coeff A) (k.coeff A)))
    (fun f => PinFlow.ext (funext fun A => zero_add (f.coeff A)))
    (fun f => PinFlow.ext (funext fun A => neg_add_cancel (f.coeff A)))
    mul_assoc' mul_comm' one_mul' left_distrib'

theorem zero_coeff (A : Finset α) : (0 : PinFlow α).coeff A = 0 := rfl
theorem one_coeff (A : Finset α) : (1 : PinFlow α).coeff A = if A = ∅ then 1 else 0 := rfl
theorem add_coeff (f g : PinFlow α) (A : Finset α) : (f + g).coeff A = f.coeff A + g.coeff A := rfl
theorem neg_coeff (f : PinFlow α) (A : Finset α) : (-f).coeff A = - f.coeff A := rfl
theorem mul_coeff (f g : PinFlow α) (A : Finset α) :
    (f * g).coeff A = ∑ B ∈ A.powerset, f.coeff B * g.coeff (A \ B) := rfl
theorem sub_coeff (f g : PinFlow α) (A : Finset α) : (f - g).coeff A = f.coeff A - g.coeff A := by
  rw [sub_eq_add_neg, add_coeff, neg_coeff, sub_eq_add_neg]

instance : PartialOrder (PinFlow α) := PartialOrder.lift PinFlow.coeff (fun _ _ h => PinFlow.ext h)

theorem le_def {f g : PinFlow α} : f ≤ g ↔ ∀ A, f.coeff A ≤ g.coeff A := Iff.rfl

theorem coeff_nonneg {f : PinFlow α} (h : 0 ≤ f) (A : Finset α) : 0 ≤ f.coeff A := le_def.mp h A

instance : IsOrderedAddMonoid (PinFlow α) where
  add_le_add_left a b h c := le_def.mpr fun A => by
    rw [add_coeff, add_coeff]
    linarith [le_def.mp h A]

instance : ZeroLEOneClass (PinFlow α) :=
  ⟨le_def.mpr fun A => by
    rw [zero_coeff, one_coeff]
    split_ifs
    · exact zero_le_one
    · exact le_rfl⟩

instance : IsOrderedRing (PinFlow α) :=
  IsOrderedRing.of_mul_nonneg fun a b ha hb => le_def.mpr fun A => by
    rw [zero_coeff, mul_coeff]
    exact Finset.sum_nonneg fun B _ => mul_nonneg (le_def.mp ha B) (le_def.mp hb _)

/-- The constants. -/
def C : ℝ →+* PinFlow α where
  toFun c := ⟨fun A => if A = ∅ then c else 0⟩
  map_one' := rfl
  map_mul' c d := by
    apply PinFlow.ext
    funext A
    show (if A = ∅ then c * d else 0) =
      ∑ B ∈ A.powerset, (if B = ∅ then c else 0) * (if A \ B = ∅ then d else 0)
    rw [Finset.sum_eq_single ∅]
    · rw [if_pos rfl, Finset.sdiff_empty]
      split_ifs
      · rfl
      · rw [mul_zero]
    · intro B _ hB
      rw [if_neg hB, zero_mul]
    · intro h
      exact absurd (Finset.empty_mem_powerset A) h
  map_zero' := by
    apply PinFlow.ext
    funext A
    show (if A = ∅ then (0 : ℝ) else 0) = 0
    rw [ite_self]
  map_add' c d := by
    apply PinFlow.ext
    funext A
    show (if A = ∅ then c + d else 0) = (if A = ∅ then c else 0) + (if A = ∅ then d else 0)
    split_ifs
    · rfl
    · rw [add_zero]

theorem C_coeff (c : ℝ) (A : Finset α) : (C c : PinFlow α).coeff A = if A = ∅ then c else 0 := rfl

theorem C_mul_coeff (c : ℝ) (f : PinFlow α) (A : Finset α) : (C c * f).coeff A = c * f.coeff A := by
  show ∑ B ∈ A.powerset, (if B = ∅ then c else 0) * f.coeff (A \ B) = c * f.coeff A
  rw [Finset.sum_eq_single ∅]
  · rw [if_pos rfl, Finset.sdiff_empty]
  · intro B _ hB
    rw [if_neg hB, zero_mul]
  · intro h
    exact absurd (Finset.empty_mem_powerset A) h

theorem C_nonneg {c : ℝ} (hc : 0 ≤ c) : (0 : PinFlow α) ≤ C c := le_def.mpr fun A => by
  rw [zero_coeff, C_coeff]
  split_ifs
  · exact hc
  · exact le_rfl

/-- The indicator of the singleton `{p}`. -/
def X (p : α) : PinFlow α := ⟨fun A => if A = {p} then 1 else 0⟩

theorem X_nonneg (p : α) : (0 : PinFlow α) ≤ X p := le_def.mpr fun A => by
  show (0 : ℝ) ≤ if A = {p} then 1 else 0
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem X_mul_coeff (p : α) (f : PinFlow α) (A : Finset α) :
    (X p * f).coeff A = if p ∈ A then f.coeff (A.erase p) else 0 := by
  show ∑ B ∈ A.powerset, (if B = {p} then (1 : ℝ) else 0) * f.coeff (A \ B) = _
  split_ifs with hp
  · rw [Finset.sum_eq_single {p}]
    · rw [if_pos rfl, one_mul, Finset.sdiff_singleton_eq_erase]
    · intro B _ hB
      rw [if_neg hB, zero_mul]
    · intro h
      exact absurd (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hp)) h
  · refine Finset.sum_eq_zero fun B hB => ?_
    rw [if_neg, zero_mul]
    rintro rfl
    exact hp (Finset.mem_powerset.mp hB (Finset.mem_singleton_self p))

/-- The value on a set, as an additive map. -/
def coeffHom (A : Finset α) : PinFlow α →+ ℝ where
  toFun f := f.coeff A
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sum_coeff {ι : Type} (s : Finset ι) (f : ι → PinFlow α) (A : Finset α) :
    (∑ i ∈ s, f i).coeff A = ∑ i ∈ s, (f i).coeff A :=
  map_sum (coeffHom A) f s

theorem mul_coeff_empty (f g : PinFlow α) : (f * g).coeff ∅ = f.coeff ∅ * g.coeff ∅ := by
  rw [mul_coeff, Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty]

end PinFlow
#print axioms PinFlow.instCommRing
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

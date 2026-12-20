import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Rat.Star
import Mathlib.Tactic.Linarith
/-!
The ring of set functions with the disjoint-union convolution (clyde-highdeep).
No `sorry`.  Additive, Mathlib only.

`SF α` is `Finset α → ℚ` with pointwise addition and the product
`(f * g) A = sum over B subset A of f B * g (A \ B)`; it is a commutative ring, ordered
coefficientwise.  A sum over the ways to split a set `A` among the members of a finite family is
a coefficient of a product in this ring (`prod_coeff_le`).

* `SF.C` : the constants, a ring homomorphism; `SF.X p` : the indicator of `{p}`.
* `SF.C_mul_coeff`, `SF.X_mul_coeff`, `SF.sum_coeff`, `SF.prod_coeff_empty` : coefficient rules.
* `SF.Supp ok f` : `f` vanishes on every set that has a member failing `ok`; closed under the
  ring operations.
* `SplitOn s A g` : `g` splits `A` among the members of `s`.
* `SF.prod_coeff_le` : for nonnegative `f`,
  `(prod_(c in s) f c) A <= sum over splittings g of prod_(c in s) (f c) (g c)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
noncomputable section

/-- A set function. -/
@[ext] structure SF (α : Type) where
  /-- The value on a set. -/
  coeff : Finset α → ℚ

namespace SF
variable {α : Type} [DecidableEq α]

instance : Zero (SF α) := ⟨⟨fun _ => 0⟩⟩
instance : One (SF α) := ⟨⟨fun A => if A = ∅ then 1 else 0⟩⟩
instance : Add (SF α) := ⟨fun f g => ⟨fun A => f.coeff A + g.coeff A⟩⟩
instance : Neg (SF α) := ⟨fun f => ⟨fun A => - f.coeff A⟩⟩
instance : Mul (SF α) :=
  ⟨fun f g => ⟨fun A => ∑ B ∈ A.powerset, f.coeff B * g.coeff (A \ B)⟩⟩

theorem mul_comm' (f g : SF α) : f * g = g * f := by
  apply SF.ext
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

theorem one_mul' (f : SF α) : 1 * f = f := by
  apply SF.ext
  funext A
  show ∑ B ∈ A.powerset, (if B = ∅ then (1 : ℚ) else 0) * f.coeff (A \ B) = f.coeff A
  rw [Finset.sum_eq_single ∅]
  · rw [if_pos rfl, one_mul, Finset.sdiff_empty]
  · intro B _ hB
    rw [if_neg hB, zero_mul]
  · intro h
    exact absurd (Finset.empty_mem_powerset A) h

theorem left_distrib' (f g k : SF α) : f * (g + k) = f * g + f * k := by
  apply SF.ext
  funext A
  show ∑ B ∈ A.powerset, f.coeff B * (g.coeff (A \ B) + k.coeff (A \ B)) =
    ∑ B ∈ A.powerset, f.coeff B * g.coeff (A \ B) + ∑ B ∈ A.powerset, f.coeff B * k.coeff (A \ B)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun B _ => mul_add _ _ _

theorem mul_assoc' (f g k : SF α) : f * g * k = f * (g * k) := by
  apply SF.ext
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

instance : CommRing (SF α) :=
  CommRing.ofMinimalAxioms
    (fun f g k => SF.ext (funext fun A => add_assoc (f.coeff A) (g.coeff A) (k.coeff A)))
    (fun f => SF.ext (funext fun A => zero_add (f.coeff A)))
    (fun f => SF.ext (funext fun A => neg_add_cancel (f.coeff A)))
    mul_assoc' mul_comm' one_mul' left_distrib'

theorem zero_coeff (A : Finset α) : (0 : SF α).coeff A = 0 := rfl
theorem one_coeff (A : Finset α) : (1 : SF α).coeff A = if A = ∅ then 1 else 0 := rfl
theorem add_coeff (f g : SF α) (A : Finset α) : (f + g).coeff A = f.coeff A + g.coeff A := rfl
theorem neg_coeff (f : SF α) (A : Finset α) : (-f).coeff A = - f.coeff A := rfl
theorem mul_coeff (f g : SF α) (A : Finset α) :
    (f * g).coeff A = ∑ B ∈ A.powerset, f.coeff B * g.coeff (A \ B) := rfl
theorem sub_coeff (f g : SF α) (A : Finset α) : (f - g).coeff A = f.coeff A - g.coeff A := by
  rw [sub_eq_add_neg, add_coeff, neg_coeff, sub_eq_add_neg]

instance : PartialOrder (SF α) := PartialOrder.lift SF.coeff (fun _ _ h => SF.ext h)

theorem le_def {f g : SF α} : f ≤ g ↔ ∀ A, f.coeff A ≤ g.coeff A := Iff.rfl

theorem coeff_nonneg {f : SF α} (h : 0 ≤ f) (A : Finset α) : 0 ≤ f.coeff A := le_def.mp h A

instance : IsOrderedAddMonoid (SF α) where
  add_le_add_left a b h c := le_def.mpr fun A => by
    rw [add_coeff, add_coeff]
    linarith [le_def.mp h A]

instance : ZeroLEOneClass (SF α) :=
  ⟨le_def.mpr fun A => by
    rw [zero_coeff, one_coeff]
    split_ifs
    · exact zero_le_one
    · exact le_rfl⟩

instance : IsOrderedRing (SF α) :=
  IsOrderedRing.of_mul_nonneg fun a b ha hb => le_def.mpr fun A => by
    rw [zero_coeff, mul_coeff]
    exact Finset.sum_nonneg fun B _ => mul_nonneg (le_def.mp ha B) (le_def.mp hb _)

/-- The constants. -/
def C : ℚ →+* SF α where
  toFun c := ⟨fun A => if A = ∅ then c else 0⟩
  map_one' := rfl
  map_mul' c d := by
    apply SF.ext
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
    apply SF.ext
    funext A
    show (if A = ∅ then (0 : ℚ) else 0) = 0
    rw [ite_self]
  map_add' c d := by
    apply SF.ext
    funext A
    show (if A = ∅ then c + d else 0) = (if A = ∅ then c else 0) + (if A = ∅ then d else 0)
    split_ifs
    · rfl
    · rw [add_zero]

theorem C_coeff (c : ℚ) (A : Finset α) : (C c : SF α).coeff A = if A = ∅ then c else 0 := rfl

theorem C_mul_coeff (c : ℚ) (f : SF α) (A : Finset α) : (C c * f).coeff A = c * f.coeff A := by
  show ∑ B ∈ A.powerset, (if B = ∅ then c else 0) * f.coeff (A \ B) = c * f.coeff A
  rw [Finset.sum_eq_single ∅]
  · rw [if_pos rfl, Finset.sdiff_empty]
  · intro B _ hB
    rw [if_neg hB, zero_mul]
  · intro h
    exact absurd (Finset.empty_mem_powerset A) h

theorem C_nonneg {c : ℚ} (hc : 0 ≤ c) : (0 : SF α) ≤ C c := le_def.mpr fun A => by
  rw [zero_coeff, C_coeff]
  split_ifs
  · exact hc
  · exact le_rfl

/-- The indicator of the singleton `{p}`. -/
def X (p : α) : SF α := ⟨fun A => if A = {p} then 1 else 0⟩

theorem X_nonneg (p : α) : (0 : SF α) ≤ X p := le_def.mpr fun A => by
  show (0 : ℚ) ≤ if A = {p} then 1 else 0
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem X_mul_coeff (p : α) (f : SF α) (A : Finset α) :
    (X p * f).coeff A = if p ∈ A then f.coeff (A.erase p) else 0 := by
  show ∑ B ∈ A.powerset, (if B = {p} then (1 : ℚ) else 0) * f.coeff (A \ B) = _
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
def coeffHom (A : Finset α) : SF α →+ ℚ where
  toFun f := f.coeff A
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sum_coeff {ι : Type} (s : Finset ι) (f : ι → SF α) (A : Finset α) :
    (∑ i ∈ s, f i).coeff A = ∑ i ∈ s, (f i).coeff A :=
  map_sum (coeffHom A) f s

theorem mul_coeff_empty (f g : SF α) : (f * g).coeff ∅ = f.coeff ∅ * g.coeff ∅ := by
  rw [mul_coeff, Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty]

theorem prod_coeff_empty {ι : Type} (s : Finset ι) (f : ι → SF α) :
    (∏ i ∈ s, f i).coeff ∅ = ∏ i ∈ s, (f i).coeff ∅ := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, one_coeff, if_pos rfl]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_coeff_empty, ih]

/-- `f` vanishes on every set that has a member failing `ok`. -/
def Supp (ok : α → Prop) (f : SF α) : Prop := ∀ A, (∃ p ∈ A, ¬ ok p) → f.coeff A = 0

theorem Supp.mul {ok : α → Prop} {f g : SF α} (hf : Supp ok f) (hg : Supp ok g) :
    Supp ok (f * g) := by
  rintro A ⟨p, hp, hnp⟩
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun B _ => ?_
  by_cases hpB : p ∈ B
  · rw [hf B ⟨p, hpB, hnp⟩, zero_mul]
  · rw [hg (A \ B) ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpB⟩, hnp⟩, mul_zero]

theorem Supp.add {ok : α → Prop} {f g : SF α} (hf : Supp ok f) (hg : Supp ok g) :
    Supp ok (f + g) := by
  intro A hA
  rw [add_coeff, hf A hA, hg A hA, add_zero]

theorem Supp.C (ok : α → Prop) (c : ℚ) : Supp ok (C c : SF α) := by
  rintro A ⟨p, hp, _⟩
  rw [C_coeff, if_neg]
  rintro rfl
  exact Finset.notMem_empty p hp

theorem Supp.one (ok : α → Prop) : Supp ok (1 : SF α) := by
  rintro A ⟨p, hp, _⟩
  rw [one_coeff, if_neg]
  rintro rfl
  exact Finset.notMem_empty p hp

theorem Supp.prod {ok : α → Prop} {ι : Type} (s : Finset ι) (f : ι → SF α)
    (h : ∀ i ∈ s, Supp ok (f i)) : Supp ok (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Supp.one ok
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Supp.mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end SF

/-- `g` splits `A` among the members of `s`: it vanishes off `s`, its values on distinct members
are disjoint, and their union is `A`. -/
def SplitOn {α ι : Type} [DecidableEq α] (s : Finset ι) (A : Finset α) (g : ι → Finset α) :
    Prop :=
  (∀ c, c ∉ s → g c = ∅) ∧ (∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → Disjoint (g c) (g c')) ∧
    s.biUnion g = A

namespace SF
variable {α : Type} [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A coefficient of a product is at most the sum over the splittings. -/
theorem prod_coeff_le (f : ι → SF α) (hf : ∀ c, 0 ≤ f c) :
    ∀ (s : Finset ι) (A : Finset α),
      (∏ c ∈ s, f c).coeff A ≤
        ∑ g ∈ (Fintype.piFinset fun _ : ι => A.powerset).filter (SplitOn s A),
          ∏ c ∈ s, (f c).coeff (g c) := by
  have hf' : ∀ c A, 0 ≤ (f c).coeff A := fun c A => le_def.mp (hf c) A
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A
    simp only [Finset.prod_empty]
    rw [one_coeff]
    split_ifs with hA
    · subst hA
      have hmem : (fun _ : ι => (∅ : Finset α)) ∈
          (Fintype.piFinset fun _ : ι => (∅ : Finset α).powerset).filter
            (SplitOn (∅ : Finset ι) (∅ : Finset α)) := by
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        exact ⟨fun _ => Finset.empty_mem_powerset _, fun _ _ => rfl,
          fun c hc => absurd hc (Finset.notMem_empty c), Finset.biUnion_empty⟩
      exact Finset.single_le_sum (f := fun _ : ι → Finset α => (1 : ℚ))
        (fun _ _ => zero_le_one) hmem
    · exact Finset.sum_nonneg fun _ _ => zero_le_one
  | insert c s hc ih =>
    intro A
    rw [Finset.prod_insert hc, mul_coeff]
    set Sg := A.powerset.sigma
      (fun B => (Fintype.piFinset fun _ : ι => (A \ B).powerset).filter (SplitOn s (A \ B)))
      with hSg
    set φ : (Σ _ : Finset α, ι → Finset α) → ι → Finset α :=
      fun σ => Function.update σ.2 c σ.1 with hφ
    have hmemSg : ∀ σ ∈ Sg, σ.1 ⊆ A ∧ (∀ c', σ.2 c' ⊆ A \ σ.1) ∧ SplitOn s (A \ σ.1) σ.2 := by
      intro σ hσ
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hσ
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h2
      exact ⟨Finset.mem_powerset.mp h1,
        fun c' => Finset.mem_powerset.mp (Fintype.mem_piFinset.mp h3 c'), h4⟩
    have hφc : ∀ σ : (Σ _ : Finset α, ι → Finset α), φ σ c = σ.1 := fun σ =>
      Function.update_self c σ.1 σ.2
    have hφne : ∀ (σ : (Σ _ : Finset α, ι → Finset α)) c', c' ≠ c → φ σ c' = σ.2 c' :=
      fun σ c' hne => Function.update_of_ne hne σ.1 σ.2
    have hinj : ∀ σ ∈ Sg, ∀ τ ∈ Sg, φ σ = φ τ → σ = τ := by
      intro σ hσ τ hτ h
      have h1 : σ.1 = τ.1 := by rw [← hφc σ, ← hφc τ, h]
      have hσc : σ.2 c = ∅ := (hmemSg σ hσ).2.2.1 c hc
      have hτc : τ.2 c = ∅ := (hmemSg τ hτ).2.2.1 c hc
      have h2 : σ.2 = τ.2 := by
        funext c'
        by_cases hcc : c' = c
        · rw [hcc, hσc, hτc]
        · rw [← hφne σ c' hcc, ← hφne τ c' hcc, h]
      exact Sigma.ext h1 (heq_of_eq h2)
    have hval : ∀ σ ∈ Sg, (f c).coeff σ.1 * ∏ c' ∈ s, (f c').coeff (σ.2 c') =
        ∏ c' ∈ insert c s, (f c').coeff (φ σ c') := by
      intro σ _
      rw [Finset.prod_insert hc, hφc]
      congr 1
      refine Finset.prod_congr rfl fun c' hc' => ?_
      rw [hφne σ c' (fun h => hc (h ▸ hc'))]
    have himg : Sg.image φ ⊆
        (Fintype.piFinset fun _ : ι => A.powerset).filter (SplitOn (insert c s) A) := by
      intro g hg
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨hBA, hsub, hoff, hdis, hun⟩ := hmemSg σ hσ
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun c' => Finset.mem_powerset.mpr ?_, ?_, ?_, ?_⟩
      · by_cases hcc : c' = c
        · rw [hcc, hφc]; exact hBA
        · rw [hφne σ c' hcc]; exact (hsub c').trans Finset.sdiff_subset
      · intro c' hc'
        have hne : c' ≠ c := fun h => hc' (h ▸ Finset.mem_insert_self c s)
        rw [hφne σ c' hne]
        exact hoff c' (fun h => hc' (Finset.mem_insert_of_mem h))
      · intro c1 hc1 c2 hc2 hne
        rcases Finset.mem_insert.mp hc1 with rfl | hc1s
        · have h2 : c2 ≠ c1 := fun h => hne h.symm
          rw [hφc, hφne σ c2 h2]
          exact Finset.disjoint_of_subset_right (hsub c2) Finset.disjoint_sdiff
        · rcases Finset.mem_insert.mp hc2 with rfl | hc2s
          · rw [hφc, hφne σ c1 hne]
            exact (Finset.disjoint_of_subset_right (hsub c1) Finset.disjoint_sdiff).symm
          · rw [hφne σ c1 (fun h => hc (h ▸ hc1s)), hφne σ c2 (fun h => hc (h ▸ hc2s))]
            exact hdis c1 hc1s c2 hc2s hne
      · rw [Finset.biUnion_insert, hφc]
        have e : s.biUnion (φ σ) = s.biUnion σ.2 :=
          Finset.biUnion_congr rfl fun c' hc' => hφne σ c' (fun h => hc (h ▸ hc'))
        rw [e, hun]
        exact Finset.union_sdiff_of_subset hBA
    calc ∑ B ∈ A.powerset, (f c).coeff B * (∏ c' ∈ s, f c').coeff (A \ B)
        ≤ ∑ B ∈ A.powerset,
            ∑ g ∈ (Fintype.piFinset fun _ : ι => (A \ B).powerset).filter (SplitOn s (A \ B)),
              (f c).coeff B * ∏ c' ∈ s, (f c').coeff (g c') := by
          refine Finset.sum_le_sum fun B _ => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (ih (A \ B)) (hf' c B)
      _ = ∑ σ ∈ Sg, (f c).coeff σ.1 * ∏ c' ∈ s, (f c').coeff (σ.2 c') := by
          rw [hSg, Finset.sum_sigma]
      _ = ∑ g ∈ Sg.image φ, ∏ c' ∈ insert c s, (f c').coeff (g c') := by
          rw [Finset.sum_image hinj]
          exact Finset.sum_congr rfl hval
      _ ≤ ∑ g ∈ (Fintype.piFinset fun _ : ι => A.powerset).filter (SplitOn (insert c s) A),
            ∏ c' ∈ insert c s, (f c').coeff (g c') :=
          Finset.sum_le_sum_of_subset_of_nonneg himg
            (fun g _ _ => Finset.prod_nonneg fun c' _ => hf' c' (g c'))

end SF

#print axioms SF.instCommRing
#print axioms SF.prod_coeff_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

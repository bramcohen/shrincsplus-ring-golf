import Uniform2754HighSourceOrderedEventOrdRunMerge
import Uniform2754HighSourceOrderedEventOrdListSlack
/-!
Polymorphic slice-potential algebra: submultiplicativity, run merging, and slack scaling.
No `sorry`, no `native_decide`.  Additive, new names; independent of the Site chain.

Instantiating `α = Site` and `P s := cc s ∈ ρ` recovers `xiW` and `slicePot` from `OrdXiInd`/`OrdSlicePot`
without pulling in excluded tables.

`xiW_abs_union_le`             : `1 ≤ Xi` gives `xiW_abs Xi P (S ∪ T) ≤ xiW_abs Xi P S * xiW_abs Xi P T`.
`slicePot_abs_union_append_le` : submultiplicativity under `(S ∪ T, l1 ++ l2)`.
`slicePot_abs_merge_cons`      : merging the first two runs saves one factor `Lam`.
`slicePot_abs_merge_cons_le`, `slicePot_abs_merge_mid_le`, `slicePot_abs_collapse_le` : run-merging bounds.
`slicePot_abs_le_of_sum_le`    : combined subset, run-count, and total-length monotonicity.
`slicePot_abs_scale`, `slicePot_abs_le_of_slack` : per-site slack scaling on slice potentials.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def xiW_abs {α : Type*} (Xi : ℝ) (P : α → Prop) (S : Finset α) : ℝ :=
  Xi ^ (if ∃ s ∈ S, P s then 1 else 0)

theorem xiW_abs_empty {α : Type*} (Xi : ℝ) (P : α → Prop) : xiW_abs Xi P ∅ = 1 := by
  simp [xiW_abs]

theorem one_le_xiW_abs {α : Type*} {Xi : ℝ} (hXi : 1 ≤ Xi) (P : α → Prop) (S : Finset α) :
    1 ≤ xiW_abs Xi P S := by
  unfold xiW_abs
  split_ifs <;> simp [hXi]

theorem xiW_abs_le_Xi {α : Type*} {Xi : ℝ} (hXi : 1 ≤ Xi) (P : α → Prop) (S : Finset α) :
    xiW_abs Xi P S ≤ Xi := by
  unfold xiW_abs
  split_ifs <;> simp [hXi]

theorem xiW_abs_le_of_subset {α : Type*} {Xi : ℝ} (hXi : 1 ≤ Xi) (P : α → Prop) {S T : Finset α}
    (h : S ⊆ T) : xiW_abs Xi P S ≤ xiW_abs Xi P T := by
  unfold xiW_abs
  by_cases hS : ∃ s ∈ S, P s
  · obtain ⟨s, hs, hPs⟩ := hS
    have hT : ∃ s ∈ T, P s := ⟨s, h hs, hPs⟩
    simp [hT, show ∃ s ∈ S, P s from ⟨s, hs, hPs⟩]
  · simp only [hS, ↓reduceIte, pow_zero]
    split_ifs <;> simp [hXi]

theorem xiW_abs_union_le {α : Type*} [DecidableEq α] {Xi : ℝ} (hXi : 1 ≤ Xi) (P : α → Prop)
    (S T : Finset α) : xiW_abs Xi P (S ∪ T) ≤ xiW_abs Xi P S * xiW_abs Xi P T := by
  unfold xiW_abs
  by_cases hS : ∃ s ∈ S, P s <;> by_cases hT : ∃ s ∈ T, P s
  · have hU : ∃ s ∈ S ∪ T, P s := by
      obtain ⟨s, hs, hPs⟩ := hS
      exact ⟨s, mem_union_left T hs, hPs⟩
    simp only [hS, hT, hU, ↓reduceIte, pow_one]
    nlinarith
  · have hU : ∃ s ∈ S ∪ T, P s := by
      obtain ⟨s, hs, hPs⟩ := hS
      exact ⟨s, mem_union_left T hs, hPs⟩
    simp only [hS, hT, hU, ↓reduceIte, pow_one, pow_zero, mul_one, le_refl]
  · have hU : ∃ s ∈ S ∪ T, P s := by
      obtain ⟨s, hs, hPs⟩ := hT
      exact ⟨s, mem_union_right S hs, hPs⟩
    simp only [hS, hT, hU, ↓reduceIte, pow_one, pow_zero, one_mul, le_refl]
  · have hU : ¬ ∃ s ∈ S ∪ T, P s := by
      rintro ⟨s, hs, hPs⟩
      rcases mem_union.mp hs with hsS | hsT
      · exact hS ⟨s, hsS, hPs⟩
      · exact hT ⟨s, hsT, hPs⟩
    simp only [hS, hT, hU, ↓reduceIte, pow_zero, mul_one, le_refl]

def slicePot_abs {α : Type*} (Lam kap Xi : ℝ) (P : α → Prop) (S : Finset α) (runs : List ℕ) : ℝ :=
  xiW_abs Xi P S * listPot Lam kap runs

theorem slicePot_abs_empty {α : Type*} (Lam kap Xi : ℝ) (P : α → Prop) :
    slicePot_abs Lam kap Xi P ∅ [] = 1 := by
  simp [slicePot_abs, xiW_abs_empty, listPot]

theorem slicePot_abs_nonneg {α : Type*} {Lam kap Xi : ℝ} (hL : 0 ≤ Lam) (hk : 0 ≤ kap) (hXi : 1 ≤ Xi)
    (P : α → Prop) (S : Finset α) (runs : List ℕ) : 0 ≤ slicePot_abs Lam kap Xi P S runs :=
  mul_nonneg (zero_le_one.trans (one_le_xiW_abs hXi P S)) (listPot_nonneg hL hk runs)

theorem slicePot_abs_union_append_le {α : Type*} [DecidableEq α] {Lam kap Xi : ℝ}
    (hL : 0 ≤ Lam) (hk : 0 ≤ kap) (hXi : 1 ≤ Xi) (P : α → Prop)
    (S T : Finset α) (l1 l2 : List ℕ) :
    slicePot_abs Lam kap Xi P (S ∪ T) (l1 ++ l2) ≤
      slicePot_abs Lam kap Xi P S l1 * slicePot_abs Lam kap Xi P T l2 := by
  unfold slicePot_abs
  rw [listPot_append]
  have hxi := xiW_abs_union_le hXi P S T
  have h1 := listPot_nonneg hL hk l1
  have h2 := listPot_nonneg hL hk l2
  have hmul : xiW_abs Xi P (S ∪ T) * (listPot Lam kap l1 * listPot Lam kap l2) ≤
      (xiW_abs Xi P S * xiW_abs Xi P T) * (listPot Lam kap l1 * listPot Lam kap l2) :=
    mul_le_mul_of_nonneg_right hxi (mul_nonneg h1 h2)
  linarith [hmul]

theorem slicePot_abs_perm {α : Type*} (Lam kap Xi : ℝ) (P : α → Prop) (S : Finset α)
    {l1 l2 : List ℕ} (h : l1.Perm l2) :
    slicePot_abs Lam kap Xi P S l1 = slicePot_abs Lam kap Xi P S l2 := by
  unfold slicePot_abs
  rw [listPot_perm Lam kap h]

theorem slicePot_abs_merge_cons {α : Type*} (Lam kap Xi : ℝ) (P : α → Prop) (S : Finset α)
    (a b : ℕ) (l : List ℕ) :
    slicePot_abs Lam kap Xi P S ((a + b) :: l) * Lam = slicePot_abs Lam kap Xi P S (a :: b :: l) := by
  unfold slicePot_abs
  rw [mul_assoc, listPot_merge_cons]

theorem slicePot_abs_merge_cons_le {α : Type*} {Lam kap Xi : ℝ} (hL : 1 ≤ Lam) (hk : 0 ≤ kap) (hXi : 1 ≤ Xi)
    (P : α → Prop) (S : Finset α) (a b : ℕ) (l : List ℕ) :
    slicePot_abs Lam kap Xi P S ((a + b) :: l) ≤ slicePot_abs Lam kap Xi P S (a :: b :: l) := by
  unfold slicePot_abs
  exact mul_le_mul_of_nonneg_left (listPot_merge_cons_le hL hk a b l)
    (zero_le_one.trans (one_le_xiW_abs hXi P S))

theorem slicePot_abs_merge_mid_le {α : Type*} {Lam kap Xi : ℝ} (hL : 1 ≤ Lam) (hk : 0 ≤ kap) (hXi : 1 ≤ Xi)
    (P : α → Prop) (S : Finset α) (l1 l2 : List ℕ) (a b : ℕ) :
    slicePot_abs Lam kap Xi P S (l1 ++ (a + b) :: l2) ≤ slicePot_abs Lam kap Xi P S (l1 ++ a :: b :: l2) := by
  unfold slicePot_abs
  exact mul_le_mul_of_nonneg_left (listPot_merge_mid_le hL hk l1 l2 a b)
    (zero_le_one.trans (one_le_xiW_abs hXi P S))

theorem slicePot_abs_collapse_le {α : Type*} {Lam kap Xi : ℝ} (hL : 1 ≤ Lam) (hk : 0 ≤ kap) (hXi : 1 ≤ Xi)
    (P : α → Prop) (S : Finset α) {l : List ℕ} (hl : l ≠ []) :
    slicePot_abs Lam kap Xi P S [l.sum] ≤ slicePot_abs Lam kap Xi P S l := by
  unfold slicePot_abs
  rw [listPot_single]
  exact mul_le_mul_of_nonneg_left (runPot_sum_le_listPot hL hk hl)
    (zero_le_one.trans (one_le_xiW_abs hXi P S))

theorem slicePot_abs_le_of_sum_le {α : Type*} {Lam kap Xi : ℝ} (hL : 1 ≤ Lam) (hk : 1 ≤ kap) (hXi : 1 ≤ Xi)
    (P : α → Prop) {S T : Finset α} {l1 l2 : List ℕ}
    (hS : S ⊆ T) (hlen : l1.length ≤ l2.length) (hsum : l1.sum ≤ l2.sum) :
    slicePot_abs Lam kap Xi P S l1 ≤ slicePot_abs Lam kap Xi P T l2 := by
  unfold slicePot_abs
  exact mul_le_mul (xiW_abs_le_of_subset hXi P hS) (listPot_le_of_sum_le hL hk hlen hsum)
    (listPot_nonneg (zero_le_one.trans hL) (zero_le_one.trans hk) l1)
    (zero_le_one.trans (one_le_xiW_abs hXi P T))

theorem slicePot_abs_scale {α : Type*} (Lam c kap Xi : ℝ) (P : α → Prop) (S : Finset α) (l : List ℕ) :
    slicePot_abs Lam (c * kap) Xi P S l = c ^ l.sum * slicePot_abs Lam kap Xi P S l := by
  unfold slicePot_abs
  rw [listPot_scale]
  ring

theorem slicePot_abs_le_of_slack {α : Type*} {Lam kap1 kap2 c Xi : ℝ}
    (hL : 0 ≤ Lam) (hk2 : 0 ≤ kap2) (h : kap2 ≤ c * kap1) (hXi : 1 ≤ Xi)
    (P : α → Prop) (S : Finset α) (l : List ℕ) :
    slicePot_abs Lam kap2 Xi P S l ≤ c ^ l.sum * slicePot_abs Lam kap1 Xi P S l := by
  rw [← slicePot_abs_scale]
  unfold slicePot_abs
  exact mul_le_mul_of_nonneg_left (listPot_mono_kap hL hk2 h l)
    (zero_le_one.trans (one_le_xiW_abs hXi P S))

#print axioms xiW_abs_union_le
#print axioms slicePot_abs_union_append_le
#print axioms slicePot_abs_perm
#print axioms slicePot_abs_merge_cons
#print axioms slicePot_abs_merge_cons_le
#print axioms slicePot_abs_merge_mid_le
#print axioms slicePot_abs_collapse_le
#print axioms slicePot_abs_le_of_sum_le
#print axioms slicePot_abs_scale
#print axioms slicePot_abs_le_of_slack
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

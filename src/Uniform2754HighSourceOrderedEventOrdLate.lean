import Uniform2754HighSourceOrderedEventOrdEarly
import Uniform2754HighSourceOrderedEventOrdRecProof
/-!
The late pinned remainder (clyde-highdeep).  No `sorry`.  Additive.
Imports `...OrdEarly` (Amine's `GCp_zero_of_pin_early`) and `...OrdRecProof`.

* `LateQ Q`: the pin family `Q` is supported on the dates `≥ 10`; `pinsOf_late`.
* `woLate`: the pinned remainder `wo` summed only over the paired pin families with `LateQ`;
  `woLate_le_wo`.
* `GCp_le_Rcrec_of_labelled`: one paired family's pinned term is at most its recursive root charge.
* `GC_le_Cg_add_woLate`: `GC N 0 ∅ ≤ Cg Γ N 0 + woLate` (the hypotheses of
  `GC_le_Cg_add_wo_of_labelled` plus the root geometry `path bit hp hr0 hrs` of `OrdEarly`).
* `GC_le_13_10_late`: `Cg Γ N 0 ≤ 15/13` and `woLate ≤ 3/10 - 2/13` give `GC N 0 ∅ ≤ 13/10`.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- A pin family supported on the dates `≥ 10`. -/
def LateQ {n : ℕ} (Q : Fin (n + 1) → Finset Site) : Prop :=
  ∀ i : Fin (n + 1), i.val ≤ 9 → Q i = ∅

theorem pinsOf_late {n : ℕ} {Q : Fin (n + 1) → Finset Site} (hQ : LateQ Q) :
    ∀ p ∈ pinsOf 0 Q, 10 ≤ p.1 := by
  intro p hp
  unfold pinsOf at hp
  rw [Finset.mem_biUnion] at hp
  obtain ⟨i, -, hi⟩ := hp
  rw [Finset.mem_image] at hi
  obtain ⟨x, hx, rfl⟩ := hi
  show 10 ≤ 0 + i.val
  by_contra hlt
  rw [hQ i (by omega)] at hx
  exact Finset.notMem_empty x hx

/-- The pinned remainder over the paired pin families supported on dates `≥ 10`. -/
def woLate (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ Q ∈ (((Finset.univ : Finset (Fin (N + 1) → Finset Site)).erase (fun _ => ∅)).filter
      (fun Q => Q 0 = ordNodes (roots 0) ∅ ∧ PairedQ roots 0 Q)).filter LateQ,
    Rcrec q r F roots a b (pinsOf 0 Q) N N 0 (pinsOf 0 Q)

theorem woLate_le_wo {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (N : ℕ) :
    woLate q r F roots a b N ≤ wo q r F roots a b N := by
  unfold woLate wo
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun Q _ _ => Rcrec_nonneg hr roots ha hb _ N _ _ _

/-- The pinned term of one paired family is at most its recursive root charge. -/
theorem GCp_le_Rcrec_of_labelled {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F)
    (roots : ℕ → Finset Site) {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (N : ℕ)
    (hL : LabelledBound q r F roots a b N) (Q : Fin (N + 1) → Finset Site)
    (hQ0 : Q 0 = ordNodes (roots 0) ∅) :
    GCp q r F roots a b N 0 ∅ Q ≤ Rcrec q r F roots a b (pinsOf 0 Q) N N 0 (pinsOf 0 Q) := by
  have hgate : ordNodes (roots 0) (∅ : Finset Site) = ∅ := by
    unfold ordNodes
    exact Finset.filter_empty _
  have hP : ∀ p ∈ pinsOf 0 Q, 0 < p.1 := by
    intro p hp
    unfold pinsOf at hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨i, -, hi⟩ := hp
    rw [Finset.mem_image] at hi
    obtain ⟨x, hx, rfl⟩ := hi
    show 0 < 0 + i.val
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [hQ0, hgate] at hx
      exact absurd hx (Finset.notMem_empty x)
    · rw [Fin.val_succ]
      omega
  have h := hL (pinsOf 0 Q) (Sfix q r F roots a b (pinsOf 0 Q) N)
    (Rcrec q r F roots a b (pinsOf 0 Q) N)
    (Sfix_nonneg hr roots ha hb _ N) (Rcrec_nonneg hr roots ha hb _ N)
    (fun t x hx => Sfix_hit roots a b _ N t x hx)
    (fun t x A ht hx _ hA _ => Sfix_forced roots a b _ ht x A hx hA)
    (fun t x A ht hx _ hp hA => Sfix_ev roots a b _ ht x A hx hp hA)
    (fun t x A ht hx _ hp hne hA => Sfix_genC roots a b _ ht x A hx hp hne hA)
    (fun t x ht hx _ hp => Sfix_gen0 roots a b _ ht x hx hp)
    (fun t => Rcrec_zero roots a b _ N t)
    (fun n t B _ => Rcrec_step roots a b _ N n t B)
    N 0 ∅ Q (by omega) rfl
  calc GCp q r F roots a b N 0 ∅ Q ≤ _ := h
    _ = _ := labelled_rhs_empty 0 _ hP _ _ N

section Late
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
  (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅)
  (hrs : ∀ a, roots (a + 1) ⊆ {rt path bit a})

include hp hr0 hrs in
/-- The assembly with the late pinned remainder: `GC N 0 ∅ ≤ Cg Γ N 0 + woLate`. -/
theorem GC_le_Cg_add_woLate {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F)
    {a b : ℕ → ℚ} (Sg : ℕ → Site → ℚ) (Γ : ℕ → ℚ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ t x, 0 ≤ Sg t x) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Γ t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ Sg t x)
    (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Sg t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c)) - 1 ≤ Sg t x)
    (N : ℕ) (hL : LabelledBound q r F roots a b N) :
    GC q r F roots a b N 0 ∅ ≤ Cg Γ N 0 + woLate q r F roots a b N := by
  rw [GC_eq_GCs_add_paired]
  refine add_le_add ?_ ?_
  · have h := GCs_le hr roots Sg Γ ha hb hroot1 hS0 hΓ1 hGam hHit hEv hGen N 0 ∅
    simpa using h
  · unfold woLate
    set S := ((Finset.univ : Finset (Fin (N + 1) → Finset Site)).erase (fun _ => ∅)).filter
      (fun Q => Q 0 = ordNodes (roots 0) ∅ ∧ PairedQ roots 0 Q) with hS
    have hz : ∀ Q ∈ S, GCp q r F roots a b N 0 ∅ Q ≠ 0 → LateQ Q := by
      intro Q _ hne i hi
      by_contra h
      exact hne (GCp_zero_of_pin_early roots path bit hp hr0 hrs N Q i hi h)
    calc ∑ Q ∈ S, GCp q r F roots a b N 0 ∅ Q
        = ∑ Q ∈ S.filter LateQ, GCp q r F roots a b N 0 ∅ Q :=
          (Finset.sum_filter_of_ne hz).symm
      _ ≤ ∑ Q ∈ S.filter LateQ, Rcrec q r F roots a b (pinsOf 0 Q) N N 0 (pinsOf 0 Q) := by
          refine Finset.sum_le_sum fun Q hQ => ?_
          have hQS := (Finset.mem_filter.mp hQ).1
          rw [hS, Finset.mem_filter] at hQS
          exact GCp_le_Rcrec_of_labelled hr roots ha hb N hL Q hQS.2.1

include hp hr0 hrs in
/-- The final glue with the late remainder: `Cg Γ N 0 ≤ 15/13` and `woLate ≤ 3/10 - 2/13` give
`GC N 0 ∅ ≤ 13/10`. -/
theorem GC_le_13_10_late {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F)
    {a b : ℕ → ℚ} (Sg : ℕ → Site → ℚ) (Γ : ℕ → ℚ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ t x, 0 ≤ Sg t x) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Γ t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ Sg t x)
    (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Sg t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c)) - 1 ≤ Sg t x)
    (N : ℕ) (hCg : Cg Γ N 0 ≤ 15 / 13)
    (hwo : woLate q r F roots a b N ≤ 3 / 10 - 2 / 13) :
    GC q r F roots a b N 0 ∅ ≤ 13 / 10 := by
  have h := GC_le_Cg_add_woLate path bit hp roots hr0 hrs hr Sg Γ ha hb hroot1 hS0 hΓ1 hGam
    hHit hEv hGen N (labelledBound_holds hr roots ha hb hroot1 N)
  linarith

end Late

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

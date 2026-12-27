import Uniform2752QuietMoment

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the replacement step of docs/reduction/Uniform2754WorkerThreeQuiet.md §3 for one helper slot and
an arbitrary test function, not only the moments.
Statement first. `replace_slot`: let `B` be a finite set with `B.card ≤ M` and `Bounds c (distribution p B M c) a pr`, and let
`F : Site → ℚ` satisfy `0 ≤ F (c+1)` (the value without the helper), `F s = F (c+1)` for `s ≠ c` outside `regions c`,
`F (c+1) ≤ F v` on `regions c`, and `F (c+1) ≤ F c`. Then
`∑ y ∈ B, F ((p y).site 44) ≤ M * ∑ s, fill c a pr s * F s`.
The hypotheses are jointly satisfiable (for example `F` constant). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
noncomputable section

variable {X : Type} [DecidableEq X]

theorem fill_weighted (c : Site) (a pr : ℚ) (F : Site → ℚ) :
    ∑ s, fill c a pr s * F s =
      a * F c + pr * ∑ v ∈ regions c, F v + (1 - a - 6 * pr) * F (c + 1) := by
  unfold fill
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  rw [sum_ite_mem, univ_inter, ← mul_sum]

theorem replace_slot (p : X → Path) (B : Finset X) (M : ℚ) (hM : (B.card : ℚ) ≤ M) (c : Site)
    (a pr : ℚ) (b : Bounds c (distribution p B M c) a pr) (F : Site → ℚ)
    (hF0 : 0 ≤ F (c + 1))
    (hflat : ∀ s, s ≠ c → s ∉ regions c → F s = F (c + 1))
    (hmono : ∀ v ∈ regions c, F (c + 1) ≤ F v) (hcen : F (c + 1) ≤ F c) :
    ∑ y ∈ B, F ((p y).site 44) ≤ M * ∑ s, fill c a pr s * F s := by
  have nz : 0 ≤ M := (Nat.cast_nonneg B.card).trans hM
  have hcnt : ∀ s, (countSite p B s : ℚ) ≤ M * distribution p B M c s :=
    fun s => count_le_mass p B M c s hM
  have step1 : ∑ y ∈ B, F ((p y).site 44) = ∑ s, (countSite p B s : ℚ) * F s := by
    rw [← sum_fiberwise (s := B) (g := fun y => (p y).site 44)]
    apply sum_congr rfl
    intro s _
    rw [sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2]), sum_const]
    simp [countSite, nsmul_eq_mul]
  have htot : ∑ s, (countSite p B s : ℚ) = B.card := by
    have : ∑ s, countSite p B s = B.card := by
      unfold countSite
      exact (card_eq_sum_card_fiberwise (f := fun y => (p y).site 44) (fun _ _ => mem_univ _)).symm
    exact_mod_cast this
  set F0 := F (c + 1) with hF0def
  have hsplit : ∑ s, (countSite p B s : ℚ) * F s =
      F0 * B.card + ∑ s, (countSite p B s : ℚ) * (F s - F0) := by
    have : ∑ s, (countSite p B s : ℚ) * F s =
        ∑ s, ((countSite p B s : ℚ) * F0 + (countSite p B s : ℚ) * (F s - F0)) :=
      sum_congr rfl fun s _ => by ring
    rw [this, sum_add_distrib, ← sum_mul, htot]
    ring
  have hnc : c ∉ regions c := (regionEnd c).1
  have hsupp : ∑ s, (countSite p B s : ℚ) * (F s - F0) =
      (countSite p B c : ℚ) * (F c - F0) + ∑ v ∈ regions c, (countSite p B v : ℚ) * (F v - F0) := by
    rw [← sum_insert (f := fun v => (countSite p B v : ℚ) * (F v - F0)) hnc]
    symm
    apply sum_subset (subset_univ _)
    intro s _ hs
    have h1 : s ≠ c := fun h => hs (mem_insert.mpr (Or.inl h))
    have h2 : s ∉ regions c := fun h => hs (mem_insert.mpr (Or.inr h))
    rw [hflat s h1 h2, sub_self, mul_zero]
  have hc : (countSite p B c : ℚ) * (F c - F0) ≤ M * a * (F c - F0) := by
    have h1 : (countSite p B c : ℚ) ≤ M * a :=
      (hcnt c).trans (mul_le_mul_of_nonneg_left b.center nz)
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have hv : ∑ v ∈ regions c, (countSite p B v : ℚ) * (F v - F0) ≤
      ∑ v ∈ regions c, M * pr * (F v - F0) := by
    refine sum_le_sum fun v hv => ?_
    have h1 : (countSite p B v : ℚ) ≤ M * pr :=
      (hcnt v).trans (mul_le_mul_of_nonneg_left (b.other v hv) nz)
    exact mul_le_mul_of_nonneg_right h1 (by linarith [hmono v hv])
  have hcard : F0 * (B.card : ℚ) ≤ F0 * M := mul_le_mul_of_nonneg_left hM hF0
  rw [step1, hsplit, hsupp, fill_weighted]
  have hrs : ∑ v ∈ regions c, M * pr * (F v - F0) =
      M * pr * ∑ v ∈ regions c, F v - M * pr * 6 * F0 := by
    rw [← mul_sum, sum_sub_distrib, sum_const, regionSize]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  nlinarith [hc, hv, hcard, hrs]

#print axioms fill_weighted
#print axioms replace_slot
end
end Short2755.Primary.RootGame.Alias29.Reentry

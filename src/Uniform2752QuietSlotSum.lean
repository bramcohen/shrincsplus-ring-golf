import Uniform2752QuietMoment
import Uniform2752QuietSlotDom

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the sum over one helper slot against a fixed site vector for the other slots, bounded by the fill
weights. This is the "its replacement no longer depends on p" step of docs/reduction/Uniform2754WorkerThreeQuiet.md §3 for a
coupled pair: the first member stays at fixed sites `e`, the second member ranges over a helper set `B` with `Bounds`.
Statement first. `moment_delta`: for `v : Site → ℚ`, `PhysicalRanks.moment x (fun j => if j = h2 then v else point mass at e j) d =
∑ s, v s * momentAt x (update e h2 s) d`. `slot_sum_le`: if `B.card ≤ M` and `Bounds x (distribution p B M x) a pr` then
`∑ y ∈ B, momentAt x (update e h2 (site 44 of y)) d ≤ M * ∑ s, fill x a pr s * momentAt x (update e h2 s) d`.
The hypotheses are jointly satisfiable (for example `B = ∅`, `M = 0`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
noncomputable section

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X]

def deltaW (e : H → Site) (h2 : H) (v : Site → ℚ) : H → Site → ℚ :=
  fun j s => if j = h2 then v s else if s = e j then 1 else 0

theorem moment_delta (x : Site) (e : H → Site) (h2 : H) (v : Site → ℚ) (d : ℕ) :
    PhysicalRanks.moment x (deltaW e h2 v) d =
      ∑ s, v s * momentAt x (Function.update e h2 s) d := by
  rw [momentEq]
  have hprod : ∀ s, (∏ j, deltaW e h2 v j (Function.update e h2 s j)) = v s := by
    intro s
    rw [← Finset.mul_prod_erase univ _ (mem_univ h2)]
    have h1 : deltaW e h2 v h2 (Function.update e h2 s h2) = v s := by simp [deltaW]
    have h3 : (∏ j ∈ univ.erase h2, deltaW e h2 v j (Function.update e h2 s j)) = 1 := by
      refine prod_eq_one fun j hj => ?_
      have hne : j ≠ h2 := ne_of_mem_erase hj
      simp [deltaW, hne, Function.update_of_ne hne]
    rw [h1, h3, mul_one]
  have hzero : ∀ e' ∈ (univ : Finset (H → Site)),
      e' ∉ (univ : Finset Site).image (fun s => Function.update e h2 s) →
      (∏ j, deltaW e h2 v j (e' j)) * momentAt x e' d = 0 := by
    intro e' _ hn
    have hex : ∃ j, j ≠ h2 ∧ e' j ≠ e j := by
      by_contra hcon
      push_neg at hcon
      apply hn
      refine mem_image.mpr ⟨e' h2, mem_univ _, ?_⟩
      funext j
      by_cases hj : j = h2
      · subst hj; simp
      · simp [Function.update_of_ne hj, (hcon j hj).symm]
    obtain ⟨j, hj, hne⟩ := hex
    rw [prod_eq_zero (mem_univ j) (by simp [deltaW, hj, hne]), zero_mul]
  have hinj : Function.Injective (fun s : Site => Function.update e h2 s) := by
    intro s t hst
    have := congrFun hst h2
    simpa using this
  rw [← Finset.sum_subset (subset_univ ((univ : Finset Site).image fun s => Function.update e h2 s)) hzero,
    sum_image (fun s _ t _ hst => hinj hst)]
  exact sum_congr rfl fun s _ => by rw [hprod s]

theorem slot_sum_le (p : X → Path) (B : Finset X) (M : ℚ) (hM : (B.card : ℚ) ≤ M) (x : Site)
    (a pr : ℚ) (e : H → Site) (h2 : H) (b : Bounds x (distribution p B M x) a pr) (d : ℕ) :
    ∑ y ∈ B, momentAt x (Function.update e h2 ((p y).site 44)) d ≤
      M * ∑ s, fill x a pr s * momentAt x (Function.update e h2 s) d := by
  have g0 : ∀ s, 0 ≤ momentAt x (Function.update e h2 s) d := fun s => momentPositive ..
  have step1 : ∑ y ∈ B, momentAt x (Function.update e h2 ((p y).site 44)) d =
      ∑ s, (countSite p B s : ℚ) * momentAt x (Function.update e h2 s) d := by
    rw [← sum_fiberwise (s := B) (g := fun y => (p y).site 44)]
    apply sum_congr rfl
    intro s _
    rw [sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2]), sum_const]
    simp [countSite, nsmul_eq_mul]
  have step2 : ∑ s, (countSite p B s : ℚ) * momentAt x (Function.update e h2 s) d ≤
      ∑ s, (M * distribution p B M x s) * momentAt x (Function.update e h2 s) d :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (count_le_mass p B M x s hM) (g0 s)
  have step3 : ∑ s, (M * distribution p B M x s) * momentAt x (Function.update e h2 s) d =
      M * PhysicalRanks.moment x (deltaW e h2 (distribution p B M x)) d := by
    rw [moment_delta, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  have hw : ∀ h s, 0 ≤ deltaW e h2 (distribution p B M x) h s := by
    intro h s
    unfold deltaW
    split_ifs <;> first | exact b.pos s | norm_num
  have hb2 : Bounds x (deltaW e h2 (distribution p B M x) h2) a pr := by
    have : deltaW e h2 (distribution p B M x) h2 = distribution p B M x := by
      funext s; simp [deltaW]
    rw [this]; exact b
  have hdom := dominates_slot x (deltaW e h2 (distribution p B M x)) h2 a pr hw hb2 d
  have hform : (fun h => if h = h2 then fill x a pr else deltaW e h2 (distribution p B M x) h) =
      deltaW e h2 (fill x a pr) := by
    funext h s
    by_cases hh : h = h2 <;> simp [deltaW, hh]
  rw [hform, moment_delta, moment_delta] at hdom
  have nz : 0 ≤ M := (Nat.cast_nonneg B.card).trans hM
  calc _ = _ := step1
    _ ≤ _ := step2
    _ = _ := step3
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [moment_delta]; exact hdom) nz

#print axioms moment_delta
#print axioms slot_sum_le
end
end Short2755.Primary.RootGame.Alias29.Reentry

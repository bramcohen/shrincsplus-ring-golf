import Uniform2752QuietReplace

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the helpers are replaced one slot at a time (docs/reduction/Uniform2754WorkerThreeQuiet.md §3,
"the comparison therefore iterates over the helpers"), for a test function of the whole site vector.
Statement first. `hybrid_le`: for helper sets `S j` (`(S j).card ≤ M j`) with `Bounds c (distribution p (S j) (M j) c) (a j) (q j)`,
and `F : (H → Site) → ℚ` with `0 ≤ F`, and for every vector `e` and slot `j`, as a function of the site at `j`: flat off `c` and
`regions c`, at least its value at `c + 1` on `regions c`, and at `c` at least its value at `c + 1`:
`∑ x ∈ Fintype.piFinset S, F (sitesOf p x) ≤ (∏ j, M j) * ∑ s : H → Site, (∏ j, fill c (a j) (q j) (s j)) * F s`.
`sum_slot`: a sum over site vectors is the sum over vectors with slot `h` at `c0` and then over the site at `h`.
The hypotheses are jointly satisfiable (for example `F` constant). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X]

theorem sum_slot (h : H) (c0 : Site) (Q : (H → Site) → ℚ) :
    ∑ e, Q e = ∑ e0 ∈ (univ : Finset (H → Site)).filter (fun e => e h = c0),
      ∑ s : Site, Q (Function.update e0 h s) := by
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (H → Site))) (t := (univ : Finset (H → Site)).filter
    (fun e => e h = c0)) (g := fun e => Function.update e h c0)
    (fun e _ => mem_filter.mpr ⟨mem_univ _, by simp⟩)]
  apply sum_congr rfl
  intro e0 he0
  have he : e0 h = c0 := (mem_filter.mp he0).2
  have hfib : (univ : Finset (H → Site)).filter (fun e => Function.update e h c0 = e0) =
      (univ : Finset Site).image (fun s => Function.update e0 h s) := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hu
      refine ⟨e h, ?_⟩
      funext j
      by_cases hj : j = h
      · subst hj; simp
      · have := congrFun hu j
        simp [Function.update_of_ne hj] at this ⊢
        exact this.symm
    · rintro ⟨s, rfl⟩
      funext j
      by_cases hj : j = h
      · subst hj; simp [he]
      · simp [Function.update_of_ne hj]
  rw [hfib, sum_image]
  intro s _ t _ hst
  have := congrFun hst h
  simpa using this

def hybW (p : X → Path) (S : H → Finset X) (M : H → ℚ) (c : Site) (a q : H → ℚ) (R : Finset H)
    (j : H) (s : Site) : ℚ :=
  if j ∈ R then M j * fill c (a j) (q j) s else (countSite p (S j) s : ℚ)

theorem hybrid_le (p : X → Path) (S : H → Finset X) (M a q : H → ℚ) (c : Site)
    (hM : ∀ j, ((S j).card : ℚ) ≤ M j)
    (hb : ∀ j, Bounds c (distribution p (S j) (M j) c) (a j) (q j))
    (F : (H → Site) → ℚ) (hF : ∀ e, 0 ≤ F e)
    (hflat : ∀ e j s, s ≠ c → s ∉ regions c →
      F (Function.update e j s) = F (Function.update e j (c + 1)))
    (hmono : ∀ e j, ∀ v ∈ regions c, F (Function.update e j (c + 1)) ≤ F (Function.update e j v))
    (hcen : ∀ e j, F (Function.update e j (c + 1)) ≤ F (Function.update e j c)) :
    ∑ x ∈ Fintype.piFinset S, F (sitesOf p x) ≤
      (∏ j, M j) * ∑ s : H → Site, (∏ j, fill c (a j) (q j) (s j)) * F s := by
  let Φ : Finset H → ℚ := fun R =>
    ∑ e : H → Site, (∏ j, hybW p S M c a q R j (e j)) * F e
  have hnn : ∀ R j s, 0 ≤ hybW p S M c a q R j s := by
    intro R j s
    unfold hybW
    split_ifs
    · exact mul_nonneg ((Nat.cast_nonneg _).trans (hM j)) (fillPositive (hb j) s)
    · positivity
  have step : ∀ R : Finset H, ∀ h ∉ R, Φ R ≤ Φ (insert h R) := by
    intro R h hR
    have hsplit : ∀ R' : Finset H, ∀ e : H → Site,
        (∏ j, hybW p S M c a q R' j (e j)) =
          hybW p S M c a q R' h (e h) * ∏ j ∈ univ.erase h, hybW p S M c a q R' j (e j) := by
      intro R' e
      rw [← Finset.mul_prod_erase univ _ (mem_univ h)]
    set ν : (H → Site) → ℚ := fun e => ∏ j ∈ univ.erase h, hybW p S M c a q R j (e j) with hν
    have hν0 : ∀ e, 0 ≤ ν e := fun e => prod_nonneg fun j _ => hnn R j _
    have hνu : ∀ e s, ν (Function.update e h s) = ν e := by
      intro e s
      refine prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hj)]
    have hins : ∀ e, ∏ j ∈ univ.erase h, hybW p S M c a q (insert h R) j (e j) = ν e := by
      intro e
      refine prod_congr rfl fun j hj => ?_
      have hne : j ≠ h := ne_of_mem_erase hj
      simp [hybW, hne]
    have hR' : ∀ e, ∏ j ∈ univ.erase h, hybW p S M c a q R j (e j) = ν e := by
      intro e; rw [← hins e]; refine prod_congr rfl fun j hj => ?_
      have hne : j ≠ h := ne_of_mem_erase hj; simp [hybW, hne]
    have hL : Φ R = ∑ e, ν e * ((countSite p (S h) (e h) : ℚ) * F e) := by
      refine sum_congr rfl fun e _ => ?_
      rw [hsplit R e, hR' e]
      simp only [hybW, if_neg hR]
      ring
    have hRr : Φ (insert h R) = ∑ e, ν e * ((M h * fill c (a h) (q h) (e h)) * F e) := by
      refine sum_congr rfl fun e _ => ?_
      rw [hsplit (insert h R) e, hins e]
      simp only [hybW, mem_insert, true_or, if_true]
      ring
    rw [hL, hRr, sum_slot h 0, sum_slot h 0]
    refine sum_le_sum fun e0 _ => ?_
    simp only [hνu, Function.update_self]
    rw [← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hν0 e0)
    have hrep := replace_slot p (S h) (M h) (hM h) c (a h) (q h) (hb h)
      (fun s => F (Function.update e0 h s)) (hF _)
      (fun s h1 h2 => hflat e0 h s h1 h2) (fun v hv => hmono e0 h v hv) (hcen e0 h)
    have hcnt : ∑ y ∈ S h, F (Function.update e0 h ((p y).site 44)) =
        ∑ s, (countSite p (S h) s : ℚ) * F (Function.update e0 h s) := by
      rw [← sum_fiberwise (s := S h) (g := fun y => (p y).site 44)]
      apply sum_congr rfl
      intro s _
      rw [sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2]), sum_const]
      simp [countSite, nsmul_eq_mul]
    rw [hcnt] at hrep
    calc ∑ s, (countSite p (S h) s : ℚ) * F (Function.update e0 h s)
        ≤ M h * ∑ s, fill c (a h) (q h) s * F (Function.update e0 h s) := hrep
      _ = ∑ s, (M h * fill c (a h) (q h) s) * F (Function.update e0 h s) := by
        rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  have hind : ∀ R : Finset H, Φ ∅ ≤ Φ R := by
    intro R
    induction R using Finset.induction_on with
    | empty => exact le_rfl
    | insert h R hR ih => exact ih.trans (step R h hR)
  have h0 : Φ ∅ = ∑ x ∈ Fintype.piFinset S, F (sitesOf p x) := by
    rw [countProjection p S F]
    simp [Φ, hybW]
  have h1 : Φ univ = (∏ j, M j) * ∑ s : H → Site, (∏ j, fill c (a j) (q j) (s j)) * F s := by
    simp only [Φ, hybW, mem_univ, if_true, prod_mul_distrib]
    rw [mul_sum]
    exact sum_congr rfl fun e _ => by ring
  rw [← h0, ← h1]
  exact hind univ

#print axioms sum_slot
#print axioms hybrid_le
end
end Short2755.Primary.RootGame.Alias29.Reentry

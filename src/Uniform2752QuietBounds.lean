import Alias29ContactsFill
import Uniform2752QuietSiteCap
import Uniform2752QuietPinCap

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the quiet and fixed-pin rows of the guard table of `docs/reduction/Uniform2754WorkerThreeQuiet.md` §3
as `Bounds` of the site distribution at time `44`, the same interface `terminalLaw` provides for histories.
Statement first. `distribution p S M c` is `countSite p S r / M` plus the unused mass `1 - S.card / M` at `c + 1`.
`bounds_of_counts`: if `S.card ≤ M`, the count at `c` is at most `a * M`, the count at every `s ∈ regions c` is at most `rate * M`,
`0 ≤ a`, `0 ≤ rate` and `a + 6 * rate ≤ 1`, then `Bounds c (distribution p S M c) a rate`.
`quiet_bounds`: for a set `S` of cores of `Core k` with roots off `z.1`, none ending at the site `c` at time `44`, and
`S.card ≤ M` for `M = 39/40 * (u - 1) * 2^44` (the survivor link): `Bounds c (distribution (routeOf k) S M c) 0 (5 / 9984)`.
`pin_bounds`: for `Sparse p blank S 4 (2^40)`, a common site at time `4`, none ending at `c`, and `S.card ≤ 2^40`:
`Bounds c (distribution p S (2^40) c) 0 (1 / 2048)`.
The hypotheses are jointly satisfiable (for example `S = ∅`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
noncomputable section

theorem bounds_of_counts {X : Type} (p : X → Path) (S : Finset X) (M : ℚ) (c : Site) (a rate : ℚ)
    (hM : (S.card : ℚ) ≤ M) (ha : 0 ≤ a) (hr : 0 ≤ rate)
    (hcen : (countSite p S c : ℚ) ≤ a * M)
    (hoth : ∀ s ∈ regions c, (countSite p S s : ℚ) ≤ rate * M)
    (hv : a + 6 * rate ≤ 1) :
    Bounds c (distribution p S M c) a rate := by
  have nz : 0 ≤ M := (Nat.cast_nonneg S.card).trans hM
  have f : (S.card : ℚ) / M ≤ 1 := div_le_one_of_le₀ hM nz
  have pos (r : Site) : 0 ≤ (if r = c + 1 then 1 - S.card / M else 0) := by
    split <;> linarith
  have e : c ≠ c + 1 := by
    intro q
    have : (0 : Site) = 1 := add_left_cancel ((add_zero _).trans q)
    contradiction
  refine ⟨fun r => add_nonneg (by positivity) (pos _), ?_, ?_, ?_, hv⟩
  · unfold distribution countSite
    rw [sum_add_distrib, ← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise
      (f := fun x => (p x).site 44) (fun _ _ => mem_univ _), sum_ite_eq', if_pos (mem_univ _)]
    ring
  · rw [distribution, if_neg e, add_zero]
    by_cases h0 : M = 0
    · rw [h0, div_zero]
      exact ha
    · exact (div_le_iff₀ (lt_of_le_of_ne nz (Ne.symm h0))).mpr hcen
  · intro r h
    have ne : r ≠ c + 1 := by
      intro eq
      subst eq
      exact (regionEnd c).2 h
    rw [distribution, if_neg ne, add_zero]
    by_cases h0 : M = 0
    · rw [h0, div_zero]
      exact hr
    · exact (div_le_iff₀ (lt_of_le_of_ne nz (Ne.symm h0))).mpr (hoth r h)

theorem countSite_val {X : Type} (p : X → Path) (S : Finset X) (s : Site) :
    countSite p S s = (S.filter (fun x => ((p x).site 44).val = s.val)).card := by
  unfold countSite
  exact congrArg Finset.card (Finset.filter_congr (fun x _ => ⟨fun h => by rw [h], fun h => Fin.ext h⟩))

theorem countSite_center {X : Type} (p : X → Path) (S : Finset X) (c : Site)
    (hoff : ∀ x ∈ S, (p x).site 44 ≠ c) : countSite p S c = 0 := by
  unfold countSite
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx h
  exact hoff x hx h

theorem quiet_bounds (k : Fin 3) (z : Core k) (S : Finset (Core k)) (c : Site)
    (hne : ∀ x ∈ S, x.1 ≠ z.1) (hoff : ∀ x ∈ S, (routeOf k x).site 44 ≠ c)
    (hcard : (S.card : ℚ) ≤ 39 / 40 * ((Event.width k - 1 : ℕ) : ℚ) * 2 ^ 44) :
    Bounds c (distribution (routeOf k) S (39 / 40 * ((Event.width k - 1 : ℕ) : ℚ) * 2 ^ 44) c)
      0 (5 / 9984) := by
  refine bounds_of_counts (routeOf k) S _ c 0 (5 / 9984) hcard le_rfl (by norm_num) ?_ ?_ (by norm_num)
  · rw [countSite_center (routeOf k) S c hoff]
    simp
  · intro s _
    have h := quiet_site_cap k z S hne s.val s.isLt
    rw [← countSite_val] at h
    have h' : (countSite (routeOf k) S s : ℚ) * 2048 ≤ ((Event.width k - 1 : ℕ) : ℚ) * 2 ^ 44 := by
      exact_mod_cast h
    linarith

theorem pin_bounds {X : Type} [DecidableEq X] (p : X → Path) (S : Finset X) (c : Site)
    (hs : Sparse p (blank : X → Unit) S 4 ((2 : ℚ) ^ 40)) (s4 : ℕ)
    (hs4 : ∀ x ∈ S, ((p x).site 4).val = s4) (hoff : ∀ x ∈ S, (p x).site 44 ≠ c)
    (hcard : (S.card : ℚ) ≤ 2 ^ 40) :
    Bounds c (distribution p S (2 ^ 40) c) 0 (1 / 2048) := by
  refine bounds_of_counts p S _ c 0 (1 / 2048) hcard le_rfl (by norm_num) ?_ ?_ (by norm_num)
  · rw [countSite_center p S c hoff]
    simp
  · intro s _
    have h := pinned_site_cap_mul p S hs s4 s.val hs4
    rw [← countSite_val] at h
    have h' : (countSite p S s : ℚ) * 2048 ≤ 2 ^ 40 := by
      exact_mod_cast h
    linarith

#print axioms bounds_of_counts
#print axioms quiet_bounds
#print axioms pin_bounds
end
end Short2755.Primary.RootGame.Alias29.Reentry

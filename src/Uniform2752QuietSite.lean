import Uniform2752QuietSil
import Alias29ContactsEvents

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): thirty-fourth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
"the site of a prefix is its unreduced location reduced mod 2049").
Statement first. For a `Path` `a` (`a.site 0` the start, `a.dir` the directions) the unreduced location after `t` steps is
`tl (a.site 0).val a.dir t`.
`site_tl`: `(a.site t).val = tl (a.site 0).val a.dir t % 2049`.
`sdiff_dif`: `sdiff (a.site t) (w.site t) = dif (tl (a.site 0).val a.dir t) (tl (w.site 0).val w.dir t)`.
`event_silent_iff`: `event a w t = .silent ↔ okStep (dif (tl (a.site 0).val a.dir t) (tl (w.site 0).val w.dir t)) (a.dir t) (w.dir t)`.
`sil_tl`: `Sil (w.site 0).val w.dir t (tl (a.site 0).val a.dir t) ↔
(a.site 0).val ≠ (w.site 0).val ∧ ∀ s < t, event a w s = .silent`.
The hypotheses are jointly satisfiable (any two paths). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem decide_toNat_eq (b : Bool) : decide (b.toNat = 1) = b := by
  cases b <;> rfl

theorem site_tl (a : Path) (t : ℕ) : (a.site t).val = tl (a.site 0).val a.dir t % 2049 := by
  induction t with
  | zero => exact (Nat.mod_eq_of_lt (a.site 0).isLt).symm
  | succ t ih =>
    have hs : (a.site (t + 1)).val = (2 * (a.site t).val + (a.dir t).toNat) % 2049 := by
      rw [a.follows t]
      rfl
    have ht : tl (a.site 0).val a.dir (t + 1) = 2 * tl (a.site 0).val a.dir t + (a.dir t).toNat := rfl
    rw [hs, ht, ih]
    omega

theorem sdiff_dif (a w : Path) (t : ℕ) :
    sdiff (a.site t) (w.site t) = dif (tl (a.site 0).val a.dir t) (tl (w.site 0).val w.dir t) := by
  unfold sdiff dif
  rw [site_tl a t, site_tl w t]

theorem event_silent_iff (a w : Path) (t : ℕ) :
    event a w t = .silent ↔
      okStep (dif (tl (a.site 0).val a.dir t) (tl (w.site 0).val w.dir t)) (a.dir t) (w.dir t) := by
  unfold event
  rw [emit_silent_excl, sdiff_dif]
  exact Iff.rfl

theorem sil_tl (a w : Path) (t : ℕ) :
    Sil (w.site 0).val w.dir t (tl (a.site 0).val a.dir t) ↔
      ((a.site 0).val ≠ (w.site 0).val ∧ ∀ s, s < t → event a w s = .silent) := by
  induction t with
  | zero =>
    constructor
    · intro h
      exact ⟨h, fun s hs => absurd hs (Nat.not_lt_zero _)⟩
    · intro h
      exact h.1
  | succ t ih =>
    have hb := toNat_le (a.dir t)
    have ht : tl (a.site 0).val a.dir (t + 1) = 2 * tl (a.site 0).val a.dir t + (a.dir t).toNat := rfl
    have hdiv : (2 * tl (a.site 0).val a.dir t + (a.dir t).toNat) / 2 = tl (a.site 0).val a.dir t := by
      omega
    have hmod : (2 * tl (a.site 0).val a.dir t + (a.dir t).toNat) % 2 = (a.dir t).toNat := by
      omega
    have hdec : decide ((2 * tl (a.site 0).val a.dir t + (a.dir t).toNat) % 2 = 1) = a.dir t := by
      rw [hmod]
      exact decide_toNat_eq _
    rw [ht]
    show (Sil (w.site 0).val w.dir t ((2 * tl (a.site 0).val a.dir t + (a.dir t).toNat) / 2) ∧
      okStep (dif ((2 * tl (a.site 0).val a.dir t + (a.dir t).toNat) / 2)
        (tl (w.site 0).val w.dir t))
        (decide ((2 * tl (a.site 0).val a.dir t + (a.dir t).toNat) % 2 = 1)) (w.dir t)) ↔ _
    rw [hdiv, hdec, ih]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun s hs => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | h
      · exact h2 s h
      · rw [h]
        exact (event_silent_iff a w t).mpr h3
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun s hs => h2 s (by omega)⟩, (event_silent_iff a w t).mp (h2 t (by omega))⟩

#print axioms site_tl
#print axioms event_silent_iff
#print axioms sil_tl
end Short2755.Primary.RootGame.Alias29.Reentry

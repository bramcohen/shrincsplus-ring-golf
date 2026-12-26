import Mathlib.Tactic.Ring
import Uniform2752QuietLinear

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): thirteenth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the two omissions of `darkDeficitStep`: no mass at `1024`/`1025` from an interval that stays within distance `1023`
of the target, for `t ≤ 10` and for the injection term with `3 * 2^m - 1 < 1024`).
Statement first. A band `[b, b + L)` is near `2049 * k` with radius `S` when `2049 * k + 1 ≤ b + S` and `b + L ≤ 2049 * k + S`
(every element is within `S - 1` of `2049 * k`).
`cnt_eq_zero`: if the band is near `2049 * k` with radius `S ≤ 1024`, then `cnt b L r = 0` for `r = 1024` and `r = 1025`.
`Ui_cnt_near`: for bits `cs` (each `≤ 1`), `1 ≤ b`, and a band near `2049 * k` with radius `R + 1`, the vector
`Ui cs (cnt b L)` agrees with `cnt b' (2 ^ cs.length * L)` for a band that is near `2049 * k'` with radius `(R + 1) * 2 ^ cs.length`.
`Ui_cnt_zero_at`: if moreover `(R + 1) * 2 ^ cs.length ≤ 1024` then `Ui cs (cnt b L) r = 0` for `r = 1024` and `r = 1025`.
The hypotheses are jointly satisfiable (`b = 1`, `L = 1`, `k = 0`, `R = 1`, `cs = []`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem cnt_eq_zero (b L k S r : ℕ) (h1 : 2049 * k + 1 ≤ b + S) (h2 : b + L ≤ 2049 * k + S)
    (hS : S ≤ 1024) (hr : r = 1024 ∨ r = 1025) : cnt b L r = 0 := by
  unfold cnt
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  rw [mem_band] at hx
  obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
  omega

theorem Ui_cnt_near (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) :
    ∀ (b L k R : ℕ), 1 ≤ b → 2049 * k ≤ b + R → b + L ≤ 2049 * k + R + 1 →
      ∃ b' k' : ℕ, 1 ≤ b' ∧ Agree (Ui cs (cnt b L)) (cnt b' (2 ^ cs.length * L)) ∧
        2049 * k' + 1 ≤ b' + (R + 1) * 2 ^ cs.length ∧
        b' + 2 ^ cs.length * L ≤ 2049 * k' + (R + 1) * 2 ^ cs.length := by
  induction cs with
  | nil =>
    intro b L k R hb h1 h2
    refine ⟨b, k, hb, ?_, ?_, ?_⟩
    · intro r _
      simp [Ui]
    · simp only [List.length_nil, pow_zero, Nat.mul_one, Nat.one_mul]
      omega
    · simp only [List.length_nil, pow_zero, Nat.mul_one, Nat.one_mul]
      omega
  | cons c cs ih =>
    intro b L k R hb h1 h2
    have hc : c ≤ 1 := hcs c (List.mem_cons_self ..)
    obtain ⟨b', k', hb', e, g1, g2⟩ := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      (2 * b - c) (2 * L) (2 * k) (2 * R + 1) (by omega) (by omega) (by omega)
    have e1 : (2 * R + 1 + 1) * 2 ^ cs.length = (R + 1) * 2 ^ (cs.length + 1) := by ring
    have e2 : 2 ^ cs.length * (2 * L) = 2 ^ (cs.length + 1) * L := by ring
    have hag := (Ui_agree cs (U_cnt c b L hc hb)).trans e
    rw [e2] at hag
    rw [e1] at g1 g2
    rw [e2] at g2
    simp only [List.length_cons]
    exact ⟨b', k', hb', hag, g1, g2⟩

theorem Ui_cnt_zero_at (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) (b L k R : ℕ) (hb : 1 ≤ b)
    (h1 : 2049 * k ≤ b + R) (h2 : b + L ≤ 2049 * k + R + 1)
    (hbig : (R + 1) * 2 ^ cs.length ≤ 1024) (r : ℕ) (hr : r = 1024 ∨ r = 1025) :
    Ui cs (cnt b L) r = 0 := by
  obtain ⟨b', k', hb', e, g1, g2⟩ := Ui_cnt_near cs hcs b L k R hb h1 h2
  have hr2 : r < 2049 := by omega
  rw [e r hr2]
  exact cnt_eq_zero b' _ k' _ r g1 g2 hbig hr

#print axioms cnt_eq_zero
#print axioms Ui_cnt_near
#print axioms Ui_cnt_zero_at
end Short2755.Primary.RootGame.Alias29.Reentry

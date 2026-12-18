import Uniform2754CallsTrace
import Uniform2754Signing
import Alias29Powers
import Mathlib.Algebra.Order.BigOperators.Expect

/-! From owner visits to the exponential charges in Uniform2754Signing.
The stage bound needs an unconditional fresh-work moment and a failure
probability on the same distribution. No conditional cost estimate is used. -/
namespace Uniform2754.Calls
open Alt131 (BUDGET_SIGN sibC pL)
open Uniform2754.Signing Finset BigOperators
noncomputable section
set_option maxHeartbeats 400000

def Width.row : Width → Nat
  | .w16 => 1 | .w32 => 2 | .w64 => 3

abbrev R := Alias29.Signing.rate BUDGET_SIGN

theorem rate_one : 1 ≤ R := by
  unfold R Alias29.Signing.rate
  exact Real.one_le_rpow (by norm_num) (by positivity)

/-- Specialize the shared power inequality to the new witnesses. -/
theorem row_bound (i : ℕ) (hi : i < 16) : R ^ rows.getD i 0 ≤ (z i : ℝ) := by
  have hl : i < ws.length := by rw [ws_n.2]; exact hi
  have h := List.all_eq_true.mp ws_ok (ws.getD i (0,0,0,1,0)) (by
    rw [← List.getElem_eq_getD (h := hl)]; exact List.getElem_mem hl)
  obtain ⟨hd,he,hp⟩ := of_decide_eq_true h
  have g := Alias29.Signing.grid hd he hp
  have hn : (ws.getD i (0,0,0,1,0)).1 = rows.getD i 0 := by
    rw [← ws_n.1,← List.getElem_eq_getD (h := hl),
      ← List.getElem_eq_getD (h := by rw [List.length_map];exact hl),List.getElem_map]
  rw [hn] at g
  unfold z
  push_cast
  exact g

def overhead (w : Width) := cost (fixed w) + reserve + 1
def feeAt (w : Width) := fee (w.row + 3)

theorem links (w : Width) :
    cost (fixed w) = build w.owners ∧ reserve = 3508 ∧
    overhead w + feeAt w = rows.getD w.row 0 ∧
    overhead w + cost (search w) ≤ rows.getD 15 0 ∧
    cost (search w) + 722181 ≤ rows.getD 8 0 ∧
    722181 ≤ rows.getD 8 0 ∧ sibC 0 = rows.getD 12 0 ∧ w.row < 16 := by
  cases w <;> decide +kernel

variable {w : Width}

/-- The reserve may pay for additional calls on each visit, even on failure. -/
theorem Visit.padded (v : Visit w) {extra : ℕ} (h : extra ≤ reserve) :
    v.calls + extra ≤ overhead w + v.work := by
  have := v.calls_le
  unfold overhead
  omega

theorem Visit.repeat_le (v : Visit w) {extra : ℕ} (h : extra ≤ reserve) :
    R ^ (v.calls + extra) ≤ (z 15 : ℝ) * (zC 0 : ℝ) := by
  obtain ⟨_,_,_,a,_,b,_⟩ := links w
  have c := v.work_le
  have d := v.padded h
  have p : v.calls + extra ≤ rows.getD 15 0 + rows.getD 8 0 := by omega
  refine (pow_le_pow_right₀ rate_one p).trans ?_
  rw [pow_add]
  have r := zero_le_one.trans rate_one
  exact mul_le_mul (row_bound 15 (by decide)) (row_bound 8 (by decide))
    (pow_nonneg r _) ((pow_nonneg r _).trans (row_bound 15 (by decide)))

variable {Ω : Type} [Fintype Ω] (visit : Ω → Visit w) (extra : Ω → ℕ)
    (failed : Ω → Bool)

def stage (success retry : ℝ) :=
  𝔼 a, if failed a then R ^ ((visit a).calls + extra a + sibC 0) * retry
       else R ^ ((visit a).calls + extra a) * success

theorem success_le (he : ∀ a, extra a ≤ reserve)
    (hm : (𝔼 a, R ^ (visit a).work) ≤ (Sr 0 : ℝ) * R ^ feeAt w) :
    (𝔼 a, R ^ ((visit a).calls + extra a)) ≤ (Sr 0 : ℝ) * (z w.row : ℝ) := by
  obtain ⟨_,_,e,_,_,_,_,hi⟩ := links w
  have p : 0 ≤ R := zero_le_one.trans rate_one
  calc
    _ ≤ 𝔼 a, R ^ (overhead w + (visit a).work) := by
      exact Finset.expect_le_expect fun a _ => pow_le_pow_right₀ rate_one ((visit a).padded (he a))
    _ = R ^ overhead w * (𝔼 a, R ^ (visit a).work) := by simp only [pow_add, mul_expect]
    _ ≤ R ^ overhead w * ((Sr 0 : ℝ) * R ^ feeAt w) :=
      mul_le_mul_of_nonneg_left hm (pow_nonneg p _)
    _ ≤ _ := by
      rw [mul_left_comm,←pow_add,e]
      exact mul_le_mul_of_nonneg_left (row_bound _ hi)
        (by exact_mod_cast (zero_le_one.trans (signs.1 0 (by decide)).1))

theorem stage_le (he : ∀ a, extra a ≤ reserve)
    (hm : (𝔼 a, R ^ (visit a).work) ≤ (Sr 0 : ℝ) * R ^ feeAt w)
    (hf : (𝔼 a, if failed a then (1 : ℝ) else 0) ≤ (pL 0 : ℝ))
    {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    stage visit extra failed s u ≤ (z w.row : ℝ) * ((Sr 0 : ℝ) * s + (f 0 : ℝ) * u) := by
  obtain ⟨_,_,e,_,b,_,k,hi⟩ := links w
  have r : 0 ≤ R := zero_le_one.trans rate_one
  let M := rows.getD w.row 0 + rows.getD 8 0 + rows.getD 12 0
  have hard_le : R ^ M ≤ (z w.row : ℝ) * (zC 0 : ℝ) * (sib 0 : ℝ) := by
    unfold M
    rw [pow_add,pow_add]
    have zw := row_bound w.row hi
    have t := mul_le_mul zw (row_bound 8 (by decide)) (pow_nonneg r _) ((pow_nonneg r _).trans zw)
    exact mul_le_mul t (row_bound 12 (by decide)) (pow_nonneg r _)
      ((mul_nonneg (pow_nonneg r _) (pow_nonneg r _)).trans t)
  have pf : 0 ≤ (pL 0 : ℝ) := by
    refine le_trans ?_ hf
    exact Finset.expect_nonneg fun a _ => by split <;> simp
  have loss := (mul_le_mul_of_nonneg_left hf (pow_nonneg r M)).trans
    (mul_le_mul_of_nonneg_right hard_le pf)
  have gain := success_le visit extra he hm
  refine le_trans ?_ (show _ ≤ (z w.row : ℝ) * ((Sr 0 : ℝ) * s + (f 0 : ℝ) * u) from
    (add_le_add (mul_le_mul_of_nonneg_right gain hs) (mul_le_mul_of_nonneg_right loss hu)).trans
      (le_of_eq (by unfold f; push_cast; ring)))
  rw [mul_expect,expect_mul,expect_mul,←expect_add_distrib]
  refine Finset.expect_le_expect fun a _ => ?_
  by_cases h : failed a
  · simp only [h,if_true,mul_one]
    have ha := (visit a).padded (he a)
    have hw := (visit a).work_le
    have t : (visit a).calls + extra a + sibC 0 ≤ M := by unfold M; omega
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rate_one t) hu).trans
      (le_add_of_nonneg_left (mul_nonneg (pow_nonneg r _) hs))
  · simp [h]

#print axioms Visit.repeat_le
#print axioms stage_le
end
end Uniform2754.Calls

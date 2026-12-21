import Uniform2754LateWeightedDepth
import Uniform2754LateWeightedValid
import Uniform2754LateWeightedLinear

/-! Sufficient local conditions for a backward majorant of the weighted bill. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


open Rank
abbrev Estimate := ℕ → State → ℕ → ℚ

structure Run (t : ℕ) (s : State) (d : ℕ) : Prop where
  depth : d ≤ t%4
  size : d ≠ 0 → 0 < s.center ∧ s.center ≤ 3
  pending : s.pending → d = 0

theorem run_ready {t : ℕ} {v : Node} {s : State} (h : Ready t v s) :
    Run t s v.run :=
  ⟨run_le h.walk,fun e => (h.count.2 e).2,h.pending⟩

structure Upper (r : Row) (F : Estimate) : Prop where
  nn : ∀ t s d, 0 ≤ F t s d
  local_step : ∀ t ≤ r.last, ∀ u, Valid r t u → ∀ d, Run t u d →
    let s := u.reset r t
    mix s.center (quote r t s d (F (t+1))) ≤ F t {u with marks := {}} d

variable {I : Type} (S : Finset I) (w : I → ℚ) (a h z : I → ℕ)
  {r : Row} {F : Estimate} (cert : Certificate) (lt : r.last < 44) (up : Upper r F)
  (finish : ∀ s, Valid r (r.last+1) s → ∀ d,
    (∑ i ∈ S, if compatible r s (a i) (h i) (z i) then w i else 0) ≤
      F (r.last+1) {s with marks := {}} d)

include cert lt up finish in
theorem covers_bill (t : ℕ) (le : t ≤ r.last+1) (u : State) (hu : Valid r t u) :
    Covers r t (bill S w a h z rankPrice r t) (F t) u := by
  by_cases e : t = r.last+1
  · subst t
    simp only [Covers,if_true,bill_end]
    exact finish u hu
  rw [Covers,if_neg e,bill_step S w a h z rankPrice r (by omega : t ≤ r.last)]
  intro v ready
  have vs := hu.reset
  refine (step_upper cert (by omega) rfl (ready.reset r)
    (fun _ _ => up.nn _ _ _) ?_).trans
      (mul_le_mul_of_nonneg_left (up.local_step t (by omega) u hu _ (run_ready ready))
        (credit_nn t v))
  intro m w' reach
  exact covers_bill (t+1) (by omega) _ (vs.next reach m)
termination_by r.last+1-t

include cert lt up finish in
theorem root_bill :
    (∑ i ∈ S, w i * root r (future rankPrice r (a i) (h i) (z i) 0)) ≤
      root r (fun s => F 0 s 0) := by
  rw [root_sum S w r (fun i => future rankPrice r (a i) (h i) (z i) 0)]
  unfold root
  apply List.sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h0 := covers_bill S w a h z cert lt up finish 0 (by omega) _
    (Valid.first (Nat.le_of_lt_succ (List.mem_range.mp hk)))
  rw [Covers,if_neg (by omega)] at h0
  have hh := h0 {} (Ready.first k)
  simpa only [bill,creditAt,Nat.zero_mod,pow_zero,Nat.cast_one,div_one,one_mul] using hh

#print axioms root_bill
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

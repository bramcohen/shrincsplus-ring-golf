import Uniform2752MaskRows

/-! ReaderIssueBuckets2752 §4. Separate the two Boolean tests from
the implementations of the carry gate and the screened unranking. -/
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.SignRetry Uniform2752.CountScreen Uniform2752.CarryPath
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 13000

private theorem branch_eq (gate yes no : Bool)
    (subset : yes = true → gate = true)
    (rest : no = true ↔ gate = true ∧ ¬ yes = true) :
    (if gate then if yes then Decision.issue else .retry () else .skip ()) =
      if yes then .issue else if no then .retry () else .skip () := by
  cases yes with
  | false =>
    have e : no = gate := Bool.eq_iff_iff.mpr
      (rest.trans (and_iff_left (by decide : ¬ false = true)))
    subst no
    cases gate <;> rfl
  | true =>
    have e := subset rfl
    subst gate
    rfl

theorem decision {l : ℕ} (c : Fin (newCT l)) (n k : ℕ) (a : BitVec 256)
    (yes no : Bool) (ok : Draw.accept l c.val (strict l) a = yes)
    (bad : no = true ↔ a ∈ offered l c.val \ selected l c.val) :
    (unitPolicy l c).step n k () a =
      if yes then .issue else if no then .retry () else .skip () := by
  rw [Policy.step_accept]
  change (if Draw.accept l c.val (fun _ => true) a then
    if Draw.accept l c.val (strict l) a then Decision.issue else .retry () else .skip ()) = _
  have implies : Draw.accept l c.val (strict l) a = true →
      Draw.accept l c.val (fun _ => true) a = true := by
    intro h
    unfold Draw.accept at h ⊢
    cases e : Draw.decode l (Draw.read a) <;> simp [e] at h ⊢
    exact h.1
  simp only [Finset.mem_sdiff, offered, selected, Finset.mem_filter,
    Finset.mem_univ, true_and, ok] at bad
  rw [ok] at implies ⊢
  exact branch_eq _ yes no implies bad

end Uniform2752.Reuse.Mask.LogRows

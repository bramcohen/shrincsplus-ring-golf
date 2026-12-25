import FreshRetry2752
import Uniform2752Loop

/-! Local retry estimate for a refreshed frame. Both the salt base and
oracle may depend on the digest and all the fresh visit coordinates. -/
namespace Uniform2752.FreshRetry
open ShrincsGolf OracleComp Alias29.Contest Alias29.Contest.SaltWire
open Alias29.SignRetry (Decision retried)
open Loop (Job History nonce step)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open ShrincsGolfCandidate.Match Finset
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] msg

variable {Pl Ω H Out : Type} [Fintype Ω]
    (S : BitVec 256 → Option Pl) (used : Pl → Prop)
    (frame : BitVec 256 × Ω → Decision H)

theorem frame_mean :
    (𝔼 o, (retried (frame o) : ℝ)) = ((𝔼 o, retried (frame o) : ℚ) : ℝ) := by
  simp [Finset.expect_eq_sum_div_card]

variable [Nonempty Ω]

/-- A frame need only select a place on retries and cover its fresh
retries by stage failures. No condition on the successor history. -/
theorem frame_le {j : ℕ}
    (accepted : pr (fun a => ∃ s, S a = some s) ≤ ((1320465/10^11 : ℚ) : ℝ))
    (reuse : pr (fun a => ∃ s, S a = some s ∧ used s) ≤
      ((j * (683/10^16) : ℚ) : ℝ))
    (selected : ∀ a w, retried (frame (a,w)) = 1 → ∃ s, S a = some s)
    (fresh : ∀ a s, S a = some s → ¬used s → ∃ v : Visit Ω,
      ∀ w, retried (frame (a,w)) = 1 → v.fails w) :
    (𝔼 o, retried (frame o)) ≤ ceiling j := by
  let failed := fun a (_ : Pl) w => retried (frame (a,w)) = 1
  apply (Rat.cast_le (K := ℝ)).mp
  rw [← frame_mean]
  refine le_trans ?_ (retry_le S used failed accepted reuse fresh)
  unfold pr
  apply ex_le_ex
  rintro ⟨a,w⟩
  by_cases h : retried (frame (a,w)) = 1
  · obtain ⟨s,hs⟩ := selected a w h
    have hit : retry S failed (a,w) := ⟨s,hs,h⟩
    rw [h, if_pos hit, Rat.cast_one]
  · cases e : frame (a,w) <;> simp [e, retried] at h ⊢ <;> split <;> norm_num

/-- Retry part of the one-step rate law for the public loop. The current
salt must read the fresh digest. A visit returning a failure stage at
a fresh place must be covered by its four row events. -/
theorem step_le (J : Job Pl Out) (fs : History Pl) (same : J.select fs = S)
    (m : Message) (top n : ℕ) (base : BitVec 256 × Ω → Salt)
    (table : BitVec 256 × Ω → Hash)
    (current : ∀ o, table o (msg (nonce (base o) top n) m) = o.1)
    (hj : fs.length < 26)
    (accepted : pr (fun a => ∃ s, S a = some s) ≤ ((1320465/10^11 : ℚ) : ℝ))
    (reuse : pr (fun a => ∃ s, S a = some s ∧ used s) ≤
      ((fs.length * (683/10^16) : ℚ) : ℝ))
    (fresh : ∀ a s, S a = some s → ¬used s → ∃ v : Visit Ω, ∀ w stage,
      evalWithAnswerFn (table (a,w)) (J.visit (nonce (base (a,w)) top n) a s) = .inl stage →
      v.fails w) :
    (𝔼 o, (retried (step J m (base o) top (table o) n fs) : ℝ)) ≤
      ((26 / 10^12 : ℚ) : ℝ) := by
  rw [frame_mean (fun o => step J m (base o) top (table o) n fs)]
  apply Rat.cast_le.mpr
  refine (frame_le S used _ accepted reuse ?_ ?_).trans (ceiling_retry hj)
  · intro a w h
    cases e : S a with
    | some s => exact ⟨s, rfl⟩
    | none => simp [step, current, same, e, retried] at h
  · intro a s hs hu
    obtain ⟨v,cover⟩ := fresh a s hs hu
    refine ⟨v, fun w h => ?_⟩
    simp only [step, current, same, hs] at h
    split at h
    · exact cover w _ (by assumption)
    · simp [retried] at h

#print axioms frame_mean
#print axioms frame_le
#print axioms step_le

end Uniform2752.FreshRetry

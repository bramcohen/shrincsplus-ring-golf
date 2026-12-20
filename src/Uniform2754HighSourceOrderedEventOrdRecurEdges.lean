import Uniform2754HighSourceOrderedEventOrdRecurBridge

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input
open Finset
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000

variable (a : Input)

theorem scan_at (root : Bool) {len : ℕ} (h : a.scan root len = true)
    (n : ℕ) (hn : n < len) :
    a.check false (a.zone root (n+1)) (a.raw root n) (a.flag root (n-1)) = true := by
  induction len with
  | zero => omega
  | succ m ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with e|l
    · exact e.symm ▸ h.1
    · exact ih h.2 l

/-- Only the endpoint of the current cell contributes to the cut charge. -/
theorem replace_next {fb : Bool} {c e e' : Cell} {f : Flag}
    (h : a.check fb c e f = true) (hv : e'.vec = e.vec)
    (he : ∀ j, e'.flag.ok j = true → e.flag.ok j = true)
    {f' : Flag} (hf : ∀ j, f'.ok j = true → f.ok j = true) :
    a.check fb c e' f' = true := by
  simp only [check,Bool.and_eq_true,both_iff] at h ⊢
  refine ⟨h.1,fun k r => ?_⟩
  by_cases b : c.allows k r = true
  · have t := h.2 k r
    simp only [b,Bool.not_true,Bool.false_or,both_iff] at t ⊢
    intro n
    by_cases en : e'.flag.ok n = true
    · have t' := t n
      simp only [en,he n en,Bool.not_true,Bool.false_or,both_iff] at t' ⊢
      intro m
      by_cases fn : f'.ok m = true
      · simpa only [fn,hf m fn,Bool.not_true,Bool.false_or,link,hv] using t' m
      · simp [fn]
    · simp [en]
  · simp [b]

theorem ignore_price {c e : Cell} {f : Flag} {fb fb' : Bool}
    (h : a.check fb c e f = true) :
    a.check fb' { c with good := false } e f = true := by
  simp only [check,Bool.and_eq_true,both_iff] at h ⊢
  refine ⟨⟨h.1.1,fun j n => ?_⟩,fun k r => ?_⟩
  · have hv := h.1.2 j n
    simp only [finish,Bool.and_eq_true] at hv
    simpa [finish] using hv.1
  · have ht := h.2 k r
    simp only [Bool.or_eq_true,both_iff,link,Bool.and_eq_true] at ht ⊢
    rcases ht with t | t
    · exact .inl t
    right
    intro n
    rcases t n with t | t
    · exact .inl t
    right
    intro m
    rcases t m with u | u
    · exact .inl u
    exact .inr ⟨u.1,by simp⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input

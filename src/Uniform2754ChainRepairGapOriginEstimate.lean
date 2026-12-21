import Uniform2754ChainRepairGapOriginPacked

/-! In the first block only the origin windows contribute to the initial
price. A uniform bound on the forecast suffices for every other window. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {n u k : ℕ} {s : Summary}


def originQ (n : ℕ) (D : ℚ) (q : ℕ → ℚ) : Scalar :=
  fun i j w => if i = false ∧ j = false ∧ w = origin w.k then q w.k else swell n * D

theorem origin_starting (n u : ℕ) (D : ℚ) (q : ℕ → ℚ) :
    starting u n false (originQ n D q) =
      (∑ k ∈ range (n+1), (n.choose k : ℚ) * (((u-1:ℕ):ℚ)^(n-k) * q k)) / (u:ℚ)^n := by
  simp [starting,originQ,origin]

theorem origin_estimate {c : ℕ} {D : ℚ} {V : Summary → ℕ → ℚ} {q : ℕ → ℚ}
    (pos : 0 ≤ D) (out : ∀ s r, 0 ≤ V s r ∧ V s r ≤ D)
    (nn : ∀ k, k ≤ n → 0 ≤ q k)
    (cost : ∀ k, k ≤ n → ∀ s, FitsSummary n (origin k) s →
      shortCell u n 0 c k false (V s) 0 0 ≤ q k) :
    Estimate n u n 0 c V (fun _ => originQ n D q) (fun _ => D) := by
  refine ⟨fun _ => pos, out, fun a ha => (Nat.not_lt_zero a ha).elim, ?_,
    fun a ha => (Nat.not_lt_zero a ha).elim⟩
  intro i j w s fit
  by_cases h : i = false ∧ j = false ∧ w = origin w.k
  · left
    rw [originQ, if_pos h]
    obtain ⟨rfl, rfl, hw⟩ := h
    have hfit : FitsSummary n (origin w.k) s := by rw [← hw]; exact fit
    have hk : w.k ≤ n := by simpa [origin] using hfit.size
    have hx : w.x = 0 := congrArg Window.x hw
    change packed u 0 n s _ ≤ _
    rw [origin_packed hfit, clipped, hx, fit.k]
    simpa [hk, Nat.not_lt.mpr hk] using
      (max_le (nn w.k hk) (cost w.k hk s hfit))
  · right
    rw [originQ, if_neg h]

#print axioms origin_estimate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single

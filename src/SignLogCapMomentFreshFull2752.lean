import SignLogCapMomentFreshLive2752

/-! FreshLiveFibers2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open Uniform2752.Digest (Place Mark acceptance lastMax)
open Uniform2752.Loop (History)
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Retry (widthIndex)
open Uniform2752.PhysSelect (nums)
open Uniform2752.Service.TariffRerun.Strict2752 (strict2752)
open Finset BigOperators
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

open Uniform2752.SignSheet15 (rate15 blockRate_lt_rate15)

theorem hfresh_full {D : Finset Query} {T : Type} [Fintype T]
    (fee : ℕ → (D → BitVec 256) → ℕ)
    (live : ℕ → (D → BitVec 256) → Option Level)
    (kind : ℕ → (D → BitVec 256) → Kind)
    (i : ℕ) (j : Level)
    (τ : (D → BitVec 256) → T) (widthOf : (D → BitVec 256) → Width)
    (data :
      let t : Trace (D → BitVec 256) := ⟨fee,live,kind,sheetInner sheet15Flow fee live⟩
      ∀ c, (∃ h, τ h = c ∧ t.live i h = some j) →
      ∃ (q : D) (b : ℕ) (mk : Mark) (hist : History Place),
        (∀ h a, τ h = c ↔ τ (Function.update h q a) = c) ∧
        (∀ h, τ h = c → t.live i h = some j ∧ t.fee i h = b) ∧
        ∀ w : Width,
      (𝔼 h : D → BitVec 256, if τ h = c then
        (if t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
         then quote sheet15Flow t (i + 1) h else 0) else 0) ≤
      (blockRate BUDGET_SIGN ^ b * (rate15 : ℝ) * (freshSlope j * zWidth w + freshOffset j)) *
        (𝔼 h : D → BitVec 256,
          if τ h = c ∧ Uniform2752.PhysSelect.kind mk hist (h q) = .fresh w
          then (1 : ℝ) else 0))
    :
    let t : Trace (D → BitVec 256) := ⟨fee,live,kind,sheetInner sheet15Flow fee live⟩
    part sheet15Flow t i j .fresh ≤
      sheet15Flow.gain 2 * t.inner i j 2 + weight t i j * sheet15Flow.loss 2 j :=
  fresh_live_bound sheet15Flow ⟨fee,live,kind,sheetInner sheet15Flow fee live⟩
    (i := i) (j := j) τ widthOf (rate15 : ℝ) (freshSlope j) (freshOffset j) zWidth
    ((zero_le_one.trans (blockRate_one _)).trans (le_of_lt blockRate_lt_rate15))
    (freshAff_nonneg j) widthRho_sum data (sheet15Flow_hinner fee live kind i j)

#print axioms hfresh_full

end
end Alias29.U2752.LogCap.Price

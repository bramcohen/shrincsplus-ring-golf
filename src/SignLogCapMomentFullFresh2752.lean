import SignLogCapMomentFreshConcrete2752
import SignLogCapMomentCutClass2752

/-! The sheet's full fresh bound on the concrete, live cut classes. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open SignerLog (sub)
open Uniform2752.Digest (Mark)
open Uniform2752.SignSheet15 (rate15 blockRate_lt_rate15)
open Uniform2754.Calls (Width)
open Finset
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false

variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α)
  (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)

/-- The keyed message trace with the canonical inner values of the signing sheet. -/
def freshCutTrace : Trace (D → BitVec 256) :=
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  msgTrace sub sk tree mark m
    (sheetInner sheet15Flow (fun k g => feeAt sub sk tree mark k (m, g))
      (fun k g => liveAt sub sk tree mark k (m, g)))

/-- Average the width bounds on live classes of the keyed cut trace. -/
theorem hfresh_of_cut_fibers
    (hD : ∀ (i : ℕ) (g : D → BitVec 256), scanQuery sub sk i ((m, g) : Sample D) ∈ D)
    (i : ℕ) (j : Level)
    (hinv :
      let t := freshCutTrace sk top m tree0 mark0
      let τ := kap sk top m tree0 mark0 i
      let q₀ := q0C sk top m tree0 mark0 hD i
      ∀ c, (∃ g, τ g = c ∧ t.live i g = some j) →
        ∀ g a, τ g = c ↔ τ (Function.update g (q₀ c) a) = c)
    (hwidth :
      let t := freshCutTrace sk top m tree0 mark0
      let τ := kap sk top m tree0 mark0 i
      let q₀ := q0C sk top m tree0 mark0 hD i
      let b₀ := b0C sk top m tree0 mark0 i
      let mk := markC sk top m tree0 mark0 i
      let fs := fsC sk top m tree0 mark0 i
      ∀ c (w : Width), (∃ g, τ g = c ∧ t.live i g = some j) →
        (𝔼 g : D → BitVec 256, if τ g = c then
          (if t.live i g = some j ∧ t.kind i g = .fresh ∧
              widthAt sub sk (keyedView tree0 top) (keyedView mark0 top) i (m, g) = w
           then quote sheet15Flow t (i + 1) g else 0) else 0) ≤
        (blockRate BUDGET_SIGN ^ b₀ c * (rate15 : ℝ) *
          (freshSlope j * zWidth w + freshOffset j)) *
          (𝔼 g : D → BitVec 256,
            if τ g = c ∧ Uniform2752.PhysSelect.kind (mk c) (fs c) (g (q₀ c)) = .fresh w
            then (1 : ℝ) else 0)) :
    let t := freshCutTrace sk top m tree0 mark0
    part sheet15Flow t i j .fresh ≤
      sheet15Flow.gain 2 * t.inner i j 2 + weight t i j * sheet15Flow.loss 2 j := by
  let t := freshCutTrace sk top m tree0 mark0
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  have rate_nonneg : (0 : ℝ) ≤ (rate15 : ℝ) :=
    (zero_le_one.trans (blockRate_one _)).trans (le_of_lt blockRate_lt_rate15)
  exact fresh_of_live_fibers (i := i) (j := j) sheet15Flow t
    (kap sk top m tree0 mark0 i) (q0C sk top m tree0 mark0 hD i)
    (b0C sk top m tree0 mark0 i) (markC sk top m tree0 mark0 i) (fsC sk top m tree0 mark0 i)
    (fun g => widthAt sub sk tree mark i (m, g)) (rate15 : ℝ) (freshSlope j) (freshOffset j)
    zWidth rate_nonneg (freshAff_nonneg j) widthRho_sum hinv (cut_hconst i j)
    (cut_hb i j) hwidth
    (sheet15Flow_hinner (fun k g => feeAt sub sk tree mark k (m, g))
      (fun k g => liveAt sub sk tree mark k (m, g))
      (fun k g => kindAt sub sk tree mark k (m, g)) i j)

#print axioms hfresh_of_cut_fibers

end
end Alias29.U2752.LogCap.Price

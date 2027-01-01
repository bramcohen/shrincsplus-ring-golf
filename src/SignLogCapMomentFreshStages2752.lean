import SignLogCapMomentFreshPrice2752

/-! FreshStagePrice2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Finset BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace FreshCut
variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)


variable {i : ℕ} {g g' : D → BitVec 256}

open Uniform2754.Calls (Width)
open Uniform2752.SignSheet15 (priceQ quotes15 nextValAt)

/-- Per-class inputs of hfresh_w_concrete, with scan cost relative to the
    actual fee. The class equalities are proved separately on live cuts. -/
structure StageData (s : Submission) (sk : SecretKey)
    (tree : Sample D → MachineState) (mark : Sample D → Mark)
    {α : Type} (top : OracleComp HashSpec α) (m : Message) (i : ℕ) (j : Level)
    (c : Tr D) (q₀ : D) (mk : Mark) (fs : History Place) (w : Width) where
  st : StageTimes D
  succ3 : (D → BitVec 256) → Prop
  succ2 : (D → BitVec 256) → Prop
  succ1 : (D → BitVec 256) → Prop
  succ0 : (D → BitVec 256) → Prop
  scan : ∀ g, transcript s sk tree mark top i (m,g) = c →
    liveAt s sk tree mark i (m,g) = some j →
    kindAt s sk tree mark i (m,g) = .fresh →
    widthAt s sk tree mark i (m,g) = w →
    runBlocks s sk (m,g) (st.tScan g).val ≤ feeAt s sk tree mark i (m,g) + 1
  hstop : ∀ g, transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      (¬ succ3 g → costHT1 s sk m st g = 0 ∧ costHT0 s sk m st g = 0 ∧
        costOwn s sk m st g = 0 ∧ costTerm s sk tree mark m i st g = 0 ∧
        (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
          (nextValAt quotes15 j : ℝ)) ∧
      (succ3 g → ¬ succ2 g → costHT0 s sk m st g = 0 ∧ costOwn s sk m st g = 0 ∧
        costTerm s sk tree mark m i st g = 0 ∧
        (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
          (nextValAt quotes15 j : ℝ)) ∧
      (succ3 g → succ2 g → ¬ succ1 g → costOwn s sk m st g = 0 ∧
        costTerm s sk tree mark m i st g = 0 ∧
        (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
          (nextValAt quotes15 j : ℝ)) ∧
      (succ3 g → succ2 g → succ1 g → ¬ succ0 g →
        costTerm s sk tree mark m i st g = 0 ∧
        (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
          (nextValAt quotes15 j : ℝ)) ∧
      (succ3 g → succ2 g → succ1 g → succ0 g →
        costTerm s sk tree mark m i st g ≤ 154 ∧
        liveAt s sk tree mark (i + 1) (m, g) = none)
  hstage0 : ∀ d₀,
      let R := blockRate BUDGET_SIGN
      let E₀ := fun g => transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g
      (𝔼 g : D → BitVec 256, if τHT0 s sk m st g = d₀ then
        (if E₀ g then
          R ^ costOwn s sk m st g *
            (if succ0 g then (priceQ 154 : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) ≤
      (y0AtWidthQ j w : ℝ) *
        (𝔼 g : D → BitVec 256, if τHT0 s sk m st g = d₀ then
          (if E₀ g then (1 : ℝ) else 0) else 0)
  hstage1 : ∀ d₁,
      let R := blockRate BUDGET_SIGN
      let E₁ := fun g => transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g
      (𝔼 g : D → BitVec 256, if τHT1 s sk m st g = d₁ then
        (if E₁ g then
          R ^ costHT0 s sk m st g *
            (if succ1 g then (y0AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) ≤
      (y1AtWidthQ j w : ℝ) *
        (𝔼 g : D → BitVec 256, if τHT1 s sk m st g = d₁ then
          (if E₁ g then (1 : ℝ) else 0) else 0)
  hstage2 : ∀ d₂,
      let R := blockRate BUDGET_SIGN
      let E₂ := fun g => transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g
      (𝔼 g : D → BitVec 256, if τHT2 s sk m st g = d₂ then
        (if E₂ g then
          R ^ costHT1 s sk m st g *
            (if succ2 g then (y1AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) ≤
      (y2AtWidthQ j w : ℝ) *
        (𝔼 g : D → BitVec 256, if τHT2 s sk m st g = d₂ then
          (if E₂ g then (1 : ℝ) else 0) else 0)
  hstage3 :
      let R := blockRate BUDGET_SIGN
      let E₃ := fun g => transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w
      (𝔼 g : D → BitVec 256, if E₃ g then
        R ^ costHT2 s sk m st g *
          (if succ3 g then (y2AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
       else 0) ≤
      (y3AtWidthQ j w : ℝ) *
        (𝔼 g : D → BitVec 256, if transcript s sk tree mark top i (m, g) = c ∧
          Uniform2752.PhysSelect.kind mk fs (g q₀) = .fresh w then (1 : ℝ) else 0)

end FreshCut
end
end Alias29.U2752.LogCap.Price

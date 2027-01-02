import SignLogCapMomentFreshPrice2752
import SignLogCapMomentCoupling2752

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

/-- Construct `StageData` directly from `JointStageCouplings` (`CERT.3.2.6.C`, `RL-40`),
    discharging all four stage inequalities `hstage0..3` via `hstage*_of_joint_coupling`. -/
def StageData.ofJointCoupling {s : Submission} {sk : SecretKey}
    {tree : Sample D → MachineState} {mark : Sample D → Mark}
    {α : Type} {top : OracleComp HashSpec α} {m : Message} {i : ℕ} {j : Level}
    {c : Tr D} {q₀ : D} {mk : Mark} {fs : History Place} {w : Width}
    (st : StageTimes D) (succ3 succ2 succ1 succ0 : (D → BitVec 256) → Prop)
    (scan : ∀ g, transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      runBlocks s sk (m, g) (st.tScan g).val ≤ feeAt s sk tree mark i (m, g) + 1)
    (hstop : ∀ g, transcript s sk tree mark top i (m, g) = c →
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
        liveAt s sk tree mark (i + 1) (m, g) = none))
    (hsub : ∀ g, transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      Uniform2752.PhysSelect.kind mk fs (g q₀) = .fresh w)
    (jc : JointStageCouplings s sk tree mark top m i j c q₀ mk fs w st succ3 succ2 succ1 succ0) :
    StageData s sk tree mark top m i j c q₀ mk fs w where
  st := st
  succ3 := succ3
  succ2 := succ2
  succ1 := succ1
  succ0 := succ0
  scan := scan
  hstop := hstop
  hstage0 := fun d₀ => by
    haveI := jc.instFin0 d₀
    exact hstage0_of_joint_coupling s sk tree mark top m c w st
      succ3 succ2 succ1 succ0 (jc.GoodJoint0 d₀) d₀
      (jc.S_pre0 d₀) (jc.v_pre0 d₀) (jc.hpart0 d₀) (jc.hdisj0 d₀)
      (jc.carry0 d₀) (jc.hcarry0 d₀) (jc.T_steps0 d₀) (jc.stepReq0 d₀)
      (jc.hdom0 d₀) (jc.hhard0 d₀) (jc.hbad0 d₀) (jc.hfail0 d₀)
  hstage1 := fun d₁ => by
    haveI := jc.instFin1 d₁
    exact hstage1_of_joint_coupling s sk tree mark top m c w st
      succ3 succ2 succ1 (jc.GoodJoint1 d₁) d₁
      (jc.S_pre1 d₁) (jc.v_pre1 d₁) (jc.hpart1 d₁) (jc.hdisj1 d₁)
      (jc.carry1 d₁) (jc.hcarry1 d₁) (jc.T_steps1 d₁) (jc.stepReq1 d₁)
      (jc.hcost1 d₁) (jc.hhard1 d₁) (jc.hbad1 d₁) (jc.hfail1 d₁)
  hstage2 := fun d₂ => by
    haveI := jc.instFin2 d₂
    exact hstage2_of_joint_coupling s sk tree mark top m c w st
      succ3 succ2 (jc.GoodJoint2 d₂) d₂
      (jc.S_pre2 d₂) (jc.v_pre2 d₂) (jc.hpart2 d₂) (jc.hdisj2 d₂)
      (jc.carry2 d₂) (jc.hcarry2 d₂) (jc.T_steps2 d₂) (jc.stepReq2 d₂)
      (jc.hcost2 d₂) (jc.hhard2 d₂) (jc.hbad2 d₂) (jc.hfail2 d₂)
  hstage3 := by
    haveI := jc.instFin3
    exact hstage3_of_joint_coupling s sk tree mark top m c q₀ mk fs w st
      succ3 jc.GoodJoint3 hsub
      jc.S_pre3 jc.v_pre3 jc.hpart3 jc.hdisj3
      jc.carry3 jc.hcarry3 jc.T_steps3 jc.stepReq3
      jc.hcost3 jc.hhard3 jc.hbad3 jc.hfail3

#print axioms StageData.ofJointCoupling

end FreshCut
end
end Alias29.U2752.LogCap.Price

import SignLogCapMomentFreshStages2752
import SignLogCapMomentCoupling2752

/-! JointLiveWidths2752. -/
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

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
namespace FreshCut
variable {D : Finset Query}
open Uniform2754.Calls (Width)
open Uniform2752.SignSheet15 (priceQ quotes15 nextValAt)

structure JointData (s : Submission) (sk : SecretKey)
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
  jc : JointStageCouplings s sk tree mark top m i j c q₀ mk fs w st succ3 succ2 succ1 succ0

def JointData.toStages {s : Submission} {sk : SecretKey}
    {tree : Sample D → MachineState} {mark : Sample D → Mark}
    {α : Type} {top : OracleComp HashSpec α} {m : Message} {i : ℕ} {j : Level}
    {c : Tr D} {q₀ : D} {mk : Mark} {fs : History Place} {w : Width}
    (x : JointData s sk tree mark top m i j c q₀ mk fs w)
    (select : ∀ g, transcript s sk tree mark top i (m,g) = c →
      liveAt s sk tree mark i (m,g) = some j →
      kindAt s sk tree mark i (m,g) = .fresh →
      widthAt s sk tree mark i (m,g) = w →
      Uniform2752.PhysSelect.kind mk fs (g q₀) = .fresh w) :
    StageData s sk tree mark top m i j c q₀ mk fs w := by
  rcases x with ⟨st, succ3, succ2, succ1, succ0, scan, stop, jc⟩
  exact ⟨st, succ3, succ2, succ1, succ0, scan, stop,
    (fun d₀ => by
      haveI := jc.instFin0 d₀
      exact hstage0_of_joint_coupling s sk tree mark top m c w st
        succ3 succ2 succ1 succ0 (jc.GoodJoint0 d₀) d₀
        (jc.S_pre0 d₀) (jc.v_pre0 d₀) (jc.hpart0 d₀) (jc.hdisj0 d₀)
        (jc.carry0 d₀) (jc.hcarry0 d₀) (jc.T_steps0 d₀) (jc.stepReq0 d₀)
        (jc.hdom0 d₀) (jc.hhard0 d₀) (jc.hbad0 d₀) (jc.hfail0 d₀)),
    (fun d₁ => by
      haveI := jc.instFin1 d₁
      exact hstage1_of_joint_coupling s sk tree mark top m c w st
        succ3 succ2 succ1 (jc.GoodJoint1 d₁) d₁
        (jc.S_pre1 d₁) (jc.v_pre1 d₁) (jc.hpart1 d₁) (jc.hdisj1 d₁)
        (jc.carry1 d₁) (jc.hcarry1 d₁) (jc.T_steps1 d₁) (jc.stepReq1 d₁)
        (jc.hcost1 d₁) (jc.hhard1 d₁) (jc.hbad1 d₁) (jc.hfail1 d₁)),
    (fun d₂ => by
      haveI := jc.instFin2 d₂
      exact hstage2_of_joint_coupling s sk tree mark top m c w st
        succ3 succ2 (jc.GoodJoint2 d₂) d₂
        (jc.S_pre2 d₂) (jc.v_pre2 d₂) (jc.hpart2 d₂) (jc.hdisj2 d₂)
        (jc.carry2 d₂) (jc.hcarry2 d₂) (jc.T_steps2 d₂) (jc.stepReq2 d₂)
        (jc.hcost2 d₂) (jc.hhard2 d₂) (jc.hbad2 d₂) (jc.hfail2 d₂)),
    (by
      haveI := jc.instFin3
      exact hstage3_of_joint_coupling s sk tree mark top m c q₀ mk fs w st
        succ3 jc.GoodJoint3 select
        jc.S_pre3 jc.v_pre3 jc.hpart3 jc.hdisj3
        jc.carry3 jc.hcarry3 jc.T_steps3 jc.stepReq3
        jc.hcost3 jc.hhard3 jc.hbad3 jc.hfail3)⟩

#print axioms JointData.toStages
end FreshCut
end
end Alias29.U2752.LogCap.Price

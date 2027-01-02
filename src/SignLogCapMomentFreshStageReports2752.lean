import SignLogCapMomentFreshOwnerClosing2752
import SignLogCapMomentFreshStagePrice2752

namespace Alias29.U2752.LogCap.Price.FreshStageStops
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
open Uniform2752.Digest (Mark)
open Uniform2754.Calls (Width)
open FreshCut (AtWidth view SeedSeen view_iff_kap)
open Finset Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

variable {D : Finset Query} (sk : SecretKey)
variable (tree : Sample D → MachineState) (mark : Sample D → Mark)
variable (m : Message) (i : ℕ) (lower : ℕ → Test)

abbrev installedTimes : StageTimes D :=
  times (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i) installedAbort (installedPass lower)

abbrev installedSucceeds (k : ℕ) (g : D → BitVec 256) : Prop :=
  succeeds (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i) installedAbort (installedPass lower) k g

def PaidFailureReports {α : Type} (top : OracleComp HashSpec α) (j : Level) (w : Width) (c : Tr D) : Prop :=
  ∀ g, transcript sub sk tree mark top i (m, g) = c →
    liveAt sub sk tree mark i (m, g) = some j → kindAt sub sk tree mark i (m, g) = .fresh →
    widthAt sub sk tree mark i (m, g) = w → ∀ k < 4,
    (∀ p < k, installedSucceeds sk tree mark m i lower p g) →
    ¬ installedSucceeds sk tree mark m i lower k g →
    let n := endAt (fun h n => runAt sub sk (m, h) n)
      (scanTime sk tree mark m i) installedAbort (installedPass lower) (k + 1) g
    runOpen sub sk (m, g) n → (runState sub sk (m, g) n).pc = 0x1238 →
      readyOf sub sk tree mark (m, g) (i + 1) (j.val + 1) (runState sub sk (m, g) n)

variable {α : Type} (top : OracleComp HashSpec α)
variable (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
variable (mark0 : Message → (D → Option (BitVec 256)) → Mark)

def installedStageData {g₀ : D → BitVec 256} (j : Level) (w : Width)
    (hD : ∀ (i : ℕ) (g : D → BitVec 256), scanQuery sub sk i ((m, g) : Sample D) ∈ D)
    (live : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g₀) : Sample D) = some j)
    (seed : SeedSeen sk top m tree0 mark0 i g₀)
    (terminal : ∀ g, ¬ runOpen sub sk (m, g) CYCLE_LIMIT)
    (reports : PaidFailureReports sk (keyedView tree0 top) (keyedView mark0 top) m i lower top j w
      (view sk top m tree0 mark0 i g₀))
    (joint :
      let tree := keyedView tree0 top
      let mark := keyedView mark0 top
      let c := kap sk top m tree0 mark0 i g₀
      let ok := installedSucceeds sk tree mark m i lower
      JointStageCouplings sub sk tree mark top m i j (view sk top m tree0 mark0 i g₀)
        (q0C sk top m tree0 mark0 hD i c) (markC sk top m tree0 mark0 i c)
        (fsC sk top m tree0 mark0 i c) w (installedTimes sk tree mark m i lower)
        (ok 0) (ok 1) (ok 2) (ok 3)) :
    AtWidth sk top m tree0 mark0 hD i j g₀ w := by
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  let c := kap sk top m tree0 mark0 i g₀
  let ok := installedSucceeds sk tree mark m i lower
  let st := installedTimes sk tree mark m i lower
  refine StageData.ofJointCoupling st (ok 0) (ok 1) (ok 2) (ok 3) ?_ ?_ ?_ joint
  · intro g _ live_g _ _
    exact (scanTime_live sk tree mark m i live_g (terminal g)).2.2.2.le
  · intro g same live_g fresh width
    exact hstop_of_settlement sk tree mark installedAbort (installedPass lower) m i j g
      (fun k hk past fail => failed_fee_of_installed_stop sk tree mark m g (installedPass lower)
        live_g (terminal g) k past fail (reports g same live_g fresh width k hk past fail))
      (closing_fee_of_installed_owner sk tree mark lower m g live_g (terminal g))
  · intro g same live_g fresh width
    have same_class : kap sk top m tree0 mark0 i g = c := (view_iff_kap live seed (g' := g)).mp same
    let q := q0C sk top m tree0 mark0 hD i c
    have hq := (cut_hq (hD := hD) i j c g same_class live_g).symm
    have hmk := (cut_hmark i j c g same_class live_g).symm
    have hfs := (cut_hfs i j c g same_class live_g).symm
    have hpk : physKind sub sk tree mark i (m, g) = .fresh w :=
      (kindAt_fresh_iff sub sk tree mark i (m, g) w).mp ⟨fresh, width⟩
    have reply : scanReply sub sk i (m, g) = g q := by
      unfold scanReply hashOf
      rw [hq, extend, dif_pos q.property]
    rw [← hmk, ← hfs, ← reply]
    exact hpk

#print axioms installedStageData
end
end Alias29.U2752.LogCap.Price.FreshStageStops

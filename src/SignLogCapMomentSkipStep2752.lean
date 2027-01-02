import SignLogCapMomentSkipFirst2752

/-! SkipFirstReturn2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan (TFixed atHash reply)

variable {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark)

theorem installed_skip_step {x : Sample D} {i : ℕ} {j : Level}
    (hl : liveAt sub sk tree mark i x = some j)
    (hk : kindAt sub sk tree mark i x = .skip) :
    feeAt sub sk tree mark (i+1) x ≤ feeAt sub sk tree mark i x + 1 ∧
      (liveAt sub sk tree mark (i+1) x = none ∨ liveAt sub sk tree mark (i+1) x = some j) := by
  let R := readyOf sub sk tree mark
  obtain ⟨u,later,cost,last⟩ := skip_endpoint sk tree mark hl hk
  have op := trace_cut_ready sub sk R i x j hl
  have next := Cuts.skip_next (j := j) (runBlocks sub sk x)
    (runBlocks_mono sub sk x) (fun _ _ le hu => runOpen_down sk (x := x) le hu)
    (fun closed le => runBlocks_stable sk (x := x) closed le)
    (cutAt_of_live sk tree mark hl) later last
    (fun ready => (LogCap.Ready.active ready).2)
    (fun _ nr ru hr _ middle =>
      no_mid_scan sk tree mark op.2.1 op.2.2 cost last nr ru hr middle)
  have status : liveAt sub sk tree mark (i+1) x =
      Cuts.status (R x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT (i+1) := by
    change segmentLive (live0 sub sk R) (nextLive sub sk R) i x = some j at hl
    change segmentLive (live0 sub sk R) (nextLive sub sk R) (i+1) x = _
    rw [segmentLive,hl] <;> rfl
  rw [feeAt_succ_cut sk tree mark hl,feeAt_live sk tree mark hl,status]
  exact ⟨next.1.trans cost,next.2⟩

#print axioms installed_skip_step

end
end Alias29.U2752.LogCap.Price

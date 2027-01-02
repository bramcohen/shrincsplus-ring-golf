import SignLogCapMomentFirstPaidCut2752
import SignLogA5Actual2752
import R9aPaymentKept2752

/-! The bank at the exact keyed cut zero. See InstalledBootBank2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Contest OracleComp
open SignerLog (image sub)
open SignerLog.Scan.TargetStages (Started OwnerStartup startup)
open SignerLog.Scan.TargetStages.Retry.A5 (ScanKept)
open Alias29.Images.FieldTree (Node)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
noncomputable section
open Classical

theorem installed_boot_bank {D : Finset Query} (sk : SecretKey) (m : Message)
    (g : D → BitVec 256) {n j : ℕ}
    (cut : cutsG sk (topTree sk) m (treeF sk) (markF sk) g 0 = some (n,j)) :
    ∃ p : Node × Node,
      evalWithAnswerFn (hashOf ((m,g) : Sample D)) (topTree sk) = some p ∧
      BootProof.Returned sk m (hashOf ((m,g) : Sample D)) p (treeK sk ((m,g) : Sample D)) ∧
      OwnerStartup sk m (hashOf ((m,g) : Sample D)) ∧
      Started sk m (hashOf ((m,g) : Sample D))
        (evalWithAnswerFn (hashOf ((m,g) : Sample D)) (startup sk m)) ∧
      ScanKept (tailEntry sk m) (treeK sk ((m,g) : Sample D)) (hashOf ((m,g) : Sample D))
        (Signer.TopTokens.mark p) [] 0 j (runState sub sk ((m,g) : Sample D) n) := by
  let x : Sample D := (m,g)
  let h := hashOf x
  have status := status_of_ready sk (treeK sk) (markK sk) cut
  obtain ⟨level,liveStatus⟩ := Option.ne_none_iff_exists'.mp status
  have live : liveAt sub sk (treeK sk) (markK sk) 0 x = some level := liveStatus
  obtain ⟨p,T,picked,openT,readyT,startupT,tags⟩ := installed_first_scan_trace sk m 0 level g live
  obtain ⟨room,openN,readyN⟩ := Cuts.cutAt_spec cut
  have noEarlier : ¬ n < T := by
    intro early
    have still := (ready_clock sk (treeK sk) (markK sk) openT readyT).1
    have same := callsG_eq_of_runBlocks_eq sk m g (Nat.le_add_right T 12) still
    have add := callsG_append_scan sk (topTree sk) m (treeF sk) (markF sk) g openN readyN
    have seen : scanQuery sub sk 0 x ∈ callsG sk m g (n+13) := by rw [add]; simp
    have mem := (calls_execute_mono h (sub.image .sign) (entryOf sub sk x)
      (n := n+13) (T := T+12) (by omega)).subset seen
    change scanQuery sub sk 0 x ∈ callsG sk m g (T+12) at mem
    rw [same] at mem
    have prior : Before (zM sk m) (seedG sk m g) 0 (scanQuery sub sk 0 x) :=
      .inr (tags _ mem)
    rw [scanQuery_eq_stream] at prior
    exact scan_not_before' _ _ (by decide : 0 < 2^25) prior
  have roomT : T < CYCLE_LIMIT := (Nat.le_of_not_gt noEarlier).trans_lt room
  have exactCut : n = T ∧ j = 0 := by
    unfold cutsG Cuts.cutAt at cut
    split at cut
    · rename_i found
      have eq := Prod.mk.inj (Option.some.inj cut)
      have least := Nat.find_min' found ⟨roomT,openT,readyT⟩
      exact ⟨le_antisymm (eq.1 ▸ least) (Nat.le_of_not_gt noEarlier),eq.2.symm⟩
    · cases cut
  have ret : BootProof.Returned sk m h p (treeK sk x) := by
    rw [keyed_top_state]
    exact (BootProof.topAgreement sk m h p picked).returnedAtTop
  obtain ⟨_,kept,started,front⟩ := ret.arrivedKept picked
  refine ⟨p,picked,ret,front,started,?_⟩
  rw [exactCut.1,exactCut.2,startupT roomT]
  exact kept

#print axioms installed_boot_bank
end
end Alias29.U2752.LogCap.Price

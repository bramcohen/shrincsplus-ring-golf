import SignLogStageLocations2752
import SignLogRowLocal2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.Digest (Place)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

variable {D : Finset Query} (sk : SecretKey) (m : Message) (s : MachineState)


open Alias29.Shortage (Ans)
open Uniform2752.Loop (History)
open DirectRows (eligible)
open LogRows (header LocalInput)
open OracleComp.EvalDist

theorem rateDomain_covers {N : ℕ} (hN : 2^64 ≤ N) (bound : tableBound N ⊆ D) : Covers D := by
  intro z
  refine bound (mem_bound (N := N) (hashInput z) ?_)
  change (z.getReg .x11).toNat / 64 - 1 < N
  have h := (z.getReg .x11).isLt
  omega

theorem rateDomain_one {N : ℕ} (hN : 2^64 ≤ N) (bound : tableBound N ⊆ D) (q : Query) (e : q.1 = 0) :
    q ∈ D :=
  bound (mem_bound (N := N) q (by omega))

variable (mark : Digest.Mark) (lost : OracleComp HashSpec Bool)

theorem logRate (cover : Covers D)
    (one : ∀ q : Query, q.1 = 0 → q ∈ D)
    (search : ∀ (n k : ℕ) (fs : History Place) (x : RetryPrefix.Env D (2^25)),
    ReadyPhys s mark (visit sk m) (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, selectPhys mark fs a = some p →
    ∀ i : Fin 4, eligible fs p i → ∀ w : D → Ans,
      LocalInput (header (p := p) (i := i) (fun _ => one _ rfl)) s (S sk m) n x a
        (Refresh.paint (lockedRun s (LogRows.C s D) (footPhys (LogRows.C s D) (LogRows.R D)) fs) x.1 w)) :
    LogRows.Rate s mark (visit sk m) lost (LogRows.C s D) (LogRows.R D) :=
  (logLocations sk m s cover).rate_of_local (logFlags sk m) one search

end
end Alias29.U2752.SignerLog.Scan.TargetStages

import Assembly2752
import HT3LeafSimKeygen
import Top2752InitialSeek
import Top2752ScanRetry

/-!
# The keygen execution and cost fields from recovery

A first-pass retry supplies both the machine state at frame 823 and an
actual branch of the ideal first pass. Hence every first-pass PathInv
is available to the recovery proof. No assumption is needed at a picked
exit. The remaining premise concerns the branchwise recovery execution.
-/

namespace Alias29.U2752.KeygenTie
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Top (Leaf triples firstPass recover scanFull Outcome Half)
open Alias29.U2752.Top.Mem
open Alias29.Contest (footprint)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

-- Keep the first-pass computation symbolic when specializing Out.all.
attribute [local irreducible] PathInv

/-- A retry state carries the original output pointers, the last frame
address, and only an outcome reachable by the same oracle program. -/
def reached (T : Leaves) (o : Outcome) (s : MachineState) : Prop :=
  retryPass T o s ∧ Out (firstPass T) o

theorem first_reached (ls : List Leaf) (s : MachineState) (h : retrySeek ls s) :
    SimRun Keygen.Image2752.image s (firstPass (triples ls)) rootBound (fun t o c =>
      c.blocks ≤ 59570 ∧ c.cycles ≤ 130 * c.blocks + 4 * rootBound ∧
        reached (triples ls) o t) := by
  obtain ⟨seek, last, outs⟩ := h
  have run := first_priced HT3.Matched.keygen TopCall.keygen (triples ls) seek.1
  have priced : SimRun Keygen.Image2752.image s (firstPass (triples ls)) rootBound
      (fun t o c => c.blocks ≤ 59570 ∧ c.cycles ≤ 130 * c.blocks + 4 * rootBound ∧
        retryPass (triples ls) o t) := by
    refine run.conseq le_rfl ?_
    rintro t o c ⟨ro, fair, blocks⟩ steps
    refine ⟨blocks, by have := fair.1; omega, ?_⟩
    cases o with
    | picked a b => exact ⟨⟨s, ro⟩, saved_out seek.2 ro⟩
    | retry x => exact ro.retryAt seek.2 last outs
  exact (priced.inv (Out.all _)).conseq le_rfl fun _ _ _ h _ =>
    ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

/-- The only remaining execution premise is the whole recovery suffix. -/
def RecoveryRun : Prop :=
  ∀ (T : Leaves) (x : Half) (w : MachineState), RetryAt T x w → Out (firstPass T) (.retry x) →
    SimRun Keygen.Image2752.image w (recover T x) 6913925534 (fun z o c =>
      c.blocks ≤ 117080 ∧ c.cycles ≤ 130 * c.blocks + 4 * 6913925534 ∧
      TopCall.Terminal 0x1148 z (o.map (narrow ∘ scanFull.pair)) ∧ TopCall.Saved z 0x1020)

def ofRecovery (run : RecoveryRun) (sk : SecretKey) : Tie sk where
  Seek := retrySeek
  Pass := reached
  mL := 29276211
  BL := 380723
  XL := 37602250
  mP := rootBound
  BP := 59570
  XP := 4 * rootBound
  mK := 0
  XK := 0
  mR := 6913925534
  BR := 117080
  XR := 4 * 6913925534
  leaves := fun _ _ inv out => leaves_seek (Keygen.LeafSim.keygen inv out)
  first := first_reached
  picked := fun T a b w h => picked_field T a b w h.1
  retry := fun T x w h => run T x w h.1 h.2

/-- The same budget works for every key. It includes the three final
blocks, the entry and exit paths and the final halt. -/
def scanBudget : Keygen.Budget :=
  ⟨12, 380723 + 59570 + 117080, 37602250 + 4 * rootBound + 4 * 6913925534 + 0, 104⟩

theorem scan_total : scanBudget.bound = 35876961407 := by decide +kernel

theorem scan_fits : scanBudget.bound < CYCLE_LIMIT := by
  rw [scan_total]
  decide +kernel

private theorem path_at {sk : SecretKey} (t : Tie sk)
    (hm : t.mL + (t.mP + (t.mK + t.mR)) ≤
      130 * (t.BL + t.BP + t.BR) + (t.XL + t.XP + t.XR + t.XK)) :
    Keygen.Local images2752 (budgetOf t) plan sk :=
  path_of_tie t hm

private theorem scan_steps :
    29276211 + (rootBound + (0 + 6913925534)) ≤
      130 * (380723 + 59570 + 117080) +
      (37602250 + 4 * rootBound + 4 * 6913925534 + 0) := by
  decide +kernel

theorem scan_path (run : RecoveryRun) (sk : SecretKey) :
    Keygen.Local images2752 scanBudget plan sk :=
  path_at (ofRecovery run sk) scan_steps

/-- Use exactly the lifted plan footprint and transfer its existing moment
bound. The recovery proof supplies the missing local execution. -/
noncomputable def evidenceOfRecovery (run : RecoveryRun) :
    KeyEvidence images2752 Keygen.RootPackets.Pair where
  plan := plan
  budget := scanBudget
  fits := scan_fits
  path := scan_path run
  table := fun sk => footprint (liftM (plan.tree sk) : OracleComp World _)
  covers := fun _ => Finset.Subset.refl _
  cost := fun sk =>
    (Keygen.Local.budget_iff (scan_path run sk) scan_fits _ (Finset.Subset.refl _)).mp
      (Keygen.keygen_budget_map (scan_path run sk) scan_fits narrow (model sk))

#print axioms first_reached
#print axioms ofRecovery
#print axioms scan_total
#print axioms scan_fits
#print axioms scan_path
#print axioms evidenceOfRecovery

end Alias29.U2752.KeygenTie

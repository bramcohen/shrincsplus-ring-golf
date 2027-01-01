import SignAdaptiveMoment2752
import SignLogCapMomentScanFrozen2752

/-! FreshScanDomain2752. -/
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

open scoped BigOperators
variable (sk : SecretKey)

variable (tree0 : Message → (scanDomain sk → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (scanDomain sk → Option (BitVec 256)) → Mark)

structure ScanInputs where
  skip : ∀ m i, i < 2^25 → ∀ j,
    let t := atMessage sk tree0 mark0 m
    part sheet15Flow t i j .skip ≤ weight t i j * sheet15Flow.skip j
  entry : ∀ m i, i < 2^25 → ∀ j h, (atMessage sk tree0 mark0 m).live i h = some j →
    EntryGap sk (Top.root Top.scanFull sk) m tree0 mark0 h
  step : ∀ m i, i < 2^25 → ∀ j h, (atMessage sk tree0 mark0 m).live i h = some j →
    StepGap sk (Top.root Top.scanFull sk) m tree0 mark0 h
  seed : ∀ m i, i < 2^25 → ∀ j h, (atMessage sk tree0 mark0 m).live i h = some j →
    SeedSeen sk (Top.root Top.scanFull sk) m tree0 mark0 i h
  stages : ∀ m i, i < 2^25 → ∀ j h, (atMessage sk tree0 mark0 m).live i h = some j →
    ∀ w, AtWidth sk (Top.root Top.scanFull sk) m tree0 mark0
      (scan_mem sk (baseDomain sk) m) i j h w

theorem scan_laws (x : ScanInputs sk tree0 mark0) (m : Message) :
    StageLaws sheet15Flow (atMessage sk tree0 mark0 m) := by
  let t := atMessage sk tree0 mark0 m
  refine ⟨fun i _ => frozen_message sk tree0 mark0 m i,x.skip m,
    ht0_sheetInner sheet15Flow t.fee t.live t.kind,
    ht1_sheetInner sheet15Flow t.fee t.live t.kind,?_⟩
  intro i hi j
  exact hfresh_installed sk m tree0 mark0 (scan_mem sk (baseDomain sk) m)
    i j (sign_cover sk m) (x.entry m i hi j) (x.step m i hi j)
    (x.seed m i hi j) (x.stages m i hi j)

#print axioms scan_laws

end FreshCut
end
end Alias29.U2752.LogCap.Price

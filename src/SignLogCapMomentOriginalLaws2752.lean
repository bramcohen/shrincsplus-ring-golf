import SignAdaptiveMoment2752
import VerificationFixedHash
import SignLogCapMomentOriginalFrozen2752

/-! FreshOriginalPrice2752. -/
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
variable {D : Finset Query} (sk : SecretKey)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)

open scoped BigOperators

structure TableInputs where
  skip : ∀ m i, i < 2^25 → ∀ j,
    let t := onTables sk tree0 mark0 m
    part sheet15Flow t i j .skip ≤ weight t i j * sheet15Flow.skip j
  entry : ∀ m i, i < 2^25 → ∀ j h, (onTables sk tree0 mark0 m).live i h = some j →
    EntryGap sk (Top.root Top.scanFull sk) m tree0 mark0 h
  step : ∀ m i, i < 2^25 → ∀ j h, (onTables sk tree0 mark0 m).live i h = some j →
    StepGap sk (Top.root Top.scanFull sk) m tree0 mark0 h
  stages : ∀ m i, i < 2^25 → ∀ j h, (onTables sk tree0 mark0 m).live i h = some j →
    ∀ q : D, (q : Query) = scanQuery sub sk i ((m,h) : Sample D) →
    ∀ w, LiveWidth sk (Top.root Top.scanFull sk) m tree0 mark0 i j h q w

theorem table_laws (done : images2752.Termination)
    (covers : ∀ m, footprint (liftM (images2752.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (x : TableInputs sk tree0 mark0) (m : Message) :
    StageLaws sheet15Flow (onTables sk tree0 mark0 m) := by
  let t := onTables sk tree0 mark0 m
  refine ⟨fun i _ => frozen_tables sk tree0 mark0 m i,x.skip m,
    ht0_sheetInner sheet15Flow t.fee t.live t.kind,
    ht1_sheetInner sheet15Flow t.fee t.live t.kind,?_⟩
  intro i hi j
  exact hfresh_live_domain sk m tree0 mark0 i j (covers m)
    (x.entry m i hi j) (x.step m i hi j)
    (fun g _ => closed_at_limit sk done m g) (x.stages m i hi j)

#print axioms table_laws

end FreshCut
end
end Alias29.U2752.LogCap.Price

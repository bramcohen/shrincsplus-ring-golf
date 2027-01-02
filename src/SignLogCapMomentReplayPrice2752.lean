import SignLogCapMomentSharedTables2752

/-! LiveReplayTables2752. -/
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
variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)


variable {i : ℕ} {g g' : D → BitVec 256}

open Uniform2752.Digest (acceptance)
open Uniform2752.SignSheet15 (rate15 blockRate_lt_rate15)
open Uniform2752.PhysSheet (mStrat)

structure LiveEstimates where
  entry : ∀ m i, i < 2^25 → ∀ j h, (onTables sk tree0 mark0 m).live i h = some j →
    EntryGap sk (Top.root Top.scanFull sk) m tree0 mark0 h
  step : ∀ m i, i < 2^25 → ∀ j h, (onTables sk tree0 mark0 m).live i h = some j →
    StepGap sk (Top.root Top.scanFull sk) m tree0 mark0 h
  stages : ∀ m i, i < 2^25 → ∀ j h, (onTables sk tree0 mark0 m).live i h = some j →
    ∀ q : D, (q : Query) = scanQuery sub sk i ((m,h) : Sample D) →
    ∀ w, LiveWidth sk (Top.root Top.scanFull sk) m tree0 mark0 i j h q w
  shared : ∀ m i, i < 2^25 → ∀ j, SharedInputs sk m tree0 mark0 i j

theorem replay_on_tables
    (done : images2752.Termination)
    (covers : ∀ m, footprint (liftM (images2752.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (x : LiveEstimates sk tree0 mark0) (msg : Message) :
    Replay sheet15Flow (onTables sk tree0 mark0 msg) :=
  fun i hi j => shared_on_tables sk msg tree0 mark0 i hi j done (covers msg)
    (x.entry msg i hi j) (x.step msg i hi j) (x.shared msg i hi j)

def table_inputs_of_live
    (done : images2752.Termination)
    (covers : ∀ m, footprint (liftM (images2752.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (x : LiveEstimates sk tree0 mark0) : TableInputs sk tree0 mark0 where
  skip m i hi j := skip_on_tables sk m tree0 mark0 i j done (covers m)
    (x.entry m i hi j) (x.step m i hi j)
  entry := x.entry
  step := x.step
  stages := x.stages

theorem sign_price_of_live_estimates (done : images2752.Termination)
    (covers : ∀ m, footprint (liftM (images2752.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (tree : footprint (liftM (KeygenTie.plan.tree sk) : OracleComp World _) ⊆ D)
    (x : LiveEstimates sk (treeF sk) (markF sk)) :
    (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ)^16 :=
  sign_price_keyed sk done covers tree
    (table_inputs_of_live sk _ _ done covers x)
    (replay_on_tables sk _ _ done covers x)

#print axioms replay_on_tables
#print axioms table_inputs_of_live
#print axioms sign_price_of_live_estimates

end FreshCut
end
end Alias29.U2752.LogCap.Price

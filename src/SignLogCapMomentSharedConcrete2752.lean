import SignLogCapMomentReachedStops2752

/-! SharedReachedStops2752. -/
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

def ReachedInputs (i : ℕ) (j : Level) : Prop :=
    ∀ c (s : Fin 3), (∃ g,
      kap sk (Top.root Top.scanFull sk) m tree0 mark0 i g = c ∧
        (onTables sk tree0 mark0 m).live i g = some j) →
      ReachedTail sk m tree0 mark0 i j c s
        (sharedSlope j s * sharedWidthCap + sharedOffset j s)

def shared_of_reached (i : ℕ) (j : Level) (x : ReachedInputs sk m tree0 mark0 i j) :
    SharedInputs sk m tree0 mark0 i j :=
  SharedInputs.ofSheet sk m tree0 mark0 i j
    (fun c s h => tail_of_reached sk m tree0 mark0 i j c s _ (x c s h))

theorem replay_of_reached (done : images2752.Termination)
    (cover : footprint (liftM (sub.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (entry : ∀ i, i < 2^25 → ∀ j : Level, ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      EntryGap sk (Top.root Top.scanFull sk) m tree0 mark0 g)
    (step : ∀ i, i < 2^25 → ∀ j : Level, ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      StepGap sk (Top.root Top.scanFull sk) m tree0 mark0 g)
    (x : ∀ i, i < 2^25 → ∀ j, ReachedInputs sk m tree0 mark0 i j) :
    Replay sheet15Flow (onTables sk tree0 mark0 m) :=
  fun i hi j => shared_on_tables sk m tree0 mark0 i hi j done cover
    (entry i hi j) (step i hi j) (shared_of_reached sk m tree0 mark0 i j (x i hi j))

#print axioms shared_of_reached
#print axioms replay_of_reached
end FreshCut
end
end Alias29.U2752.LogCap.Price

import ReaderCompletionSplit2752
import Uniform2752MachineTransfer
import Alias29ColumnRandom

/-! ReaderCompletion2752, the single-pair placement law for the reader base draw.

`readerBaseDraw s adv D` is, by definition, `installedDraw (fun r => uniform (↥D → BitVec 256) >>=
fun z => TS b >>= fun tp => pure (r, z, tp))` at `b = readerCoinBound s adv`. Its continuation
does not depend on the raw table except through the output, so

* `installed_bind`: `installedDraw next = installedDraw pure >>= next`;
* `places_base`, `places_reader`: for any per-pair split `ψ j : X ≃ K × C' j` of the uniform table
  (`X = ↥D → BitVec 256` for the reader),
  the base draw satisfies `Places` with exterior `rawRep.I × K × (tapeRep b).I` (replicas of the raw
  table and of the tape draw) and completion `C' j`, at
  `x e j c = (rawRep.out e.1, (ψ j).symm (e.2.1, c), (tapeRep b).out e.2.2)`.

`ψ` is the choice of which table words are key-dependent at each pair (ReaderGuards §2). The
factorization of the mask through the exterior (`stable`) is not used here. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolf ShrincsGolfCandidate.CodeW
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean redraw)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins TS)
open Alias29.U2754.Images
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 35000

theorem installed_bind {Ω : Type} (next : RawTable → ProbComp Ω) :
    installedDraw next = installedDraw pure >>= next := by
  unfold installedDraw redraw
  simp only [bind_assoc, pure_bind]

/-- A replica of the raw-table draw. -/
def rawRep : Replica (installedDraw (pure : RawTable → ProbComp RawTable)) :=
  Classical.choice (replica_exists _)

/-- A replica of the tape draw. -/
def tapeRep (b : ℕ) : Replica (TS b) := Classical.choice (replica_exists _)

/-- **The single-pair placement law for the reader base draw**, at any per-pair split of the
uniform table. -/
theorem places_base {X : Type} [Fintype X] [Nonempty X] (b : ℕ) {K J : Type} [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype J] [DecidableEq J] (C' : J → Type) [∀ j, Fintype (C' j)] [∀ j, Nonempty (C' j)]
    (ψ : ∀ j, X ≃ K × C' j) :
    Places (fun i : (rawRep.I × K × (tapeRep b).I) × J => C' i.2)
      (fun e j c => (rawRep.out e.1, (ψ j).symm (e.2.1, c), (tapeRep b).out e.2.2))
      (installedDraw (pure : RawTable → ProbComp RawTable) >>= fun r => uniform X >>= fun z =>
        TS b >>= fun tp => pure (r, z, tp)) :=
  places_split C' ψ (installedDraw (pure : RawTable → ProbComp RawTable)) rawRep (TS b) (tapeRep b)

/-- The same law for the base draw as written in `readerBaseDraw`. -/
theorem places_reader {X : Type} [Fintype X] [Nonempty X] (b : ℕ) {K J : Type} [Fintype K]
    [Nonempty K] [DecidableEq K] [Fintype J] [DecidableEq J] (C' : J → Type)
    [∀ j, Fintype (C' j)] [∀ j, Nonempty (C' j)] (ψ : ∀ j, X ≃ K × C' j) :
    Places (fun i : (rawRep.I × K × (tapeRep b).I) × J => C' i.2)
      (fun e j c => (rawRep.out e.1, (ψ j).symm (e.2.1, c), (tapeRep b).out e.2.2))
      (installedDraw fun r => uniform X >>= fun z => TS b >>= fun tp => pure (r, z, tp)) := by
  have h := places_base b C' ψ
  rwa [← installed_bind] at h

#print axioms installed_bind
#print axioms places_reader
#print axioms places_base
end
end Uniform2752.Machine.Completion

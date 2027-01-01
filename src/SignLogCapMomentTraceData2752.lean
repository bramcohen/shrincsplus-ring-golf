import SignLogCapMomentTrace2752
import SignLogCapState2752
import Uniform2752PhysPick
import Uniform2752AskedReads

/-! # The data of the concrete signing trace (CERT.3.2.T)

See docs/reduction/SignLogCapMomentTrace2752.md, section "Trace data". These are the single
definitions that the CERT.3.2 leaves prove against. They take the 7.7 witness data `tree` and
`mark` as functions of the sample; in use both come from `Witness` (SignLogCapLocalWitness2752)
at the hash `extend D ∅ x.2`.

* `readyOf`: `LogCap.Ready z tree h mark`, the ready predicate the cuts are read along.
* `liveAt`, `feeAt`, `cutState`: live status, cumulative fee and machine state at each cut.
* `fsAt`: the failure history of a `ScanAt` at a live cut.
* `scanQuery`, `scanReply`: the scan coordinate `SaltWire.index z h i` and its reply.
* `physKind`, `kindAt`, `stratAt`: the selector kind `PhysSelect.kind mark fs reply`, its
  class `skip / shared / fresh`, and its shared stratum.
* `readAt`, `transcript`: the queries of the first `cutTime i` steps and the revealed table
  `D → Option (BitVec 256)`.
* `sampleTrace`, `msgTrace`: the trace on `Sample D` and on `D → BitVec 256` at a fixed
  message, for any `inner`.
* `onClass`: a function of the sample read on a transcript class, for the class-indexed
  parameters `q₀ b₀ mark fs` of `replay_of_unread`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest RiscvZkvm.Rv64
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
noncomputable section
set_option autoImplicit false
open Classical

variable {D : Finset Query}
variable (s : Submission) (sk : SecretKey) (tree : Sample D → MachineState)
  (mark : Sample D → Mark)

/-- The hash of sample `x`. -/
def hashOf (x : Sample D) : Hash := extend D ∅ x.2

/-- The start state of the sign run on sample `x`. -/
def entryOf (x : Sample D) : MachineState := initialState s .sign (sk, x.1)

/-- The ready predicate of the 7.7 witness: `∃ fs, ScanAt z tree h mark fs i j`. -/
def readyOf (x : Sample D) : ℕ → ℕ → MachineState → Prop :=
  LogCap.Ready (entryOf s sk x) (tree x) (hashOf x) (mark x)

/-- Live status at cut `i`. -/
def liveAt (i : ℕ) (x : Sample D) : Option Level :=
  segmentLive (live0 s sk (readyOf s sk tree mark)) (nextLive s sk (readyOf s sk tree mark)) i x

/-- Cumulative fee at cut `i`. -/
def feeAt (i : ℕ) (x : Sample D) : ℕ :=
  segmentFee (fee0 s sk (readyOf s sk tree mark)) (stepFee s sk (readyOf s sk tree mark))
    (segmentLive (live0 s sk (readyOf s sk tree mark)) (nextLive s sk (readyOf s sk tree mark)))
    i x

/-- Machine state at cut `i`. -/
def cutState (i : ℕ) (x : Sample D) : MachineState :=
  runState s sk x (cutTime s sk (readyOf s sk tree mark) i x)

/-- Failure history of a `ScanAt` at a live cut (empty otherwise). -/
def fsAt (i : ℕ) (x : Sample D) : History Place :=
  match liveAt s sk tree mark i x with
  | none => []
  | some j =>
    if h : ∃ fs, LogCap.ScanAt (entryOf s sk x) (tree x) (hashOf x) (mark x) fs i j.val
        (cutState s sk tree mark i x) then Classical.choose h else []

/-- The scan coordinate of scan `i`. -/
def scanQuery (i : ℕ) (x : Sample D) : Query :=
  SaltWire.index (entryOf s sk x) (hashOf x) i

/-- The reply to the scan coordinate. -/
def scanReply (i : ℕ) (x : Sample D) : BitVec 256 :=
  hashOf x (scanQuery s sk i x)

/-- The selector kind of scan `i`. -/
def physKind (i : ℕ) (x : Sample D) : Uniform2752.PhysPlan.Kind :=
  Uniform2752.PhysSelect.kind (mark x) (fsAt s sk tree mark i x) (scanReply s sk i x)

/-- The trace kind of scan `i`. -/
def kindAt (i : ℕ) (x : Sample D) : Kind :=
  match physKind s sk tree mark i x with
  | .skip => .skip
  | .fresh _ => .fresh
  | .shared _ _ => .shared

/-- The shared stratum of scan `i` (`0` unless shared at a stratum below `3`). -/
def stratAt (i : ℕ) (x : Sample D) : Fin 3 :=
  match physKind s sk tree mark i x with
  | .shared k _ => if h : k < 3 then ⟨k, h⟩ else 0
  | _ => 0

/-- Queries issued in the first `cutTime i` steps. -/
def readAt (i : ℕ) (x : Sample D) : List Query :=
  Uniform2752.Asked.calls (hashOf x)
    (Riscv.execute (s.image .sign) (cutTime s sk (readyOf s sk tree mark) i x) (entryOf s sk x))

/-- The revealed table through cut `i`: the reply at each coordinate of `D` read before it. -/
def transcript (i : ℕ) (x : Sample D) : D → Option (BitVec 256) :=
  fun q => if (q : Query) ∈ readAt s sk tree mark i x then some (x.2 q) else none

/-- The concrete trace on `Sample D`, for any `inner`. -/
def sampleTrace (inner : ℕ → Level → Fin 3 → ℝ) : Trace (Sample D) :=
  ⟨feeAt s sk tree mark, liveAt s sk tree mark, kindAt s sk tree mark, inner⟩

/-- The concrete trace at a fixed message, on `D → BitVec 256`. -/
def msgTrace (m : Message) (inner : ℕ → Level → Fin 3 → ℝ) : Trace (D → BitVec 256) :=
  ⟨fun i g => feeAt s sk tree mark i (m, g), fun i g => liveAt s sk tree mark i (m, g),
    fun i g => kindAt s sk tree mark i (m, g), inner⟩

/-- A sample function fixed by the message alone (CERT.3.2.K): the keyed instantiation of the
witness data `tree` and `mark`, so that both are constant in the table `g`. -/
def keyed {α : Type} (f : Message → α) : Sample D → α := fun x => f x.1

@[simp] theorem keyed_apply {α : Type} (f : Message → α) (m : Message) (g : D → BitVec 256) :
    keyed f ((m, g) : Sample D) = f m := rfl

/-- A function of the sample read on a transcript class `c` (`dflt` on an empty class). -/
def onClass {H T α : Type} (τ : H → T) (f : H → α) (dflt : α) (c : T) : α :=
  haveI := Classical.propDecidable (∃ y, τ y = c)
  if h : ∃ y, τ y = c then f (Classical.choose h) else dflt

theorem onClass_eq {H T α : Type} (τ : H → T) (f : H → α) (dflt : α) {y : H}
    (hconst : ∀ y', τ y' = τ y → f y' = f y) : onClass τ f dflt (τ y) = f y := by
  unfold onClass
  rw [dif_pos ⟨y, rfl⟩]
  exact hconst _ (Classical.choose_spec (⟨y, rfl⟩ : ∃ y', τ y' = τ y))

theorem sampleTrace_setup (inner : ℕ → Level → Fin 3 → ℝ) :
    sampleTrace s sk tree mark inner =
      ⟨segmentFee (fee0 s sk (readyOf s sk tree mark)) (stepFee s sk (readyOf s sk tree mark))
          (segmentLive (live0 s sk (readyOf s sk tree mark))
            (nextLive s sk (readyOf s sk tree mark))),
        segmentLive (live0 s sk (readyOf s sk tree mark)) (nextLive s sk (readyOf s sk tree mark)),
        kindAt s sk tree mark, inner⟩ := rfl

/-- A live cut of the concrete trace carries a `ScanAt` at its cut state, and `fsAt` is one. -/
theorem fsAt_scanAt {i : ℕ} {x : Sample D} {j : Level}
    (h : liveAt s sk tree mark i x = some j) :
    LogCap.ScanAt (entryOf s sk x) (tree x) (hashOf x) (mark x) (fsAt s sk tree mark i x) i j.val
      (cutState s sk tree mark i x) := by
  have hr := (trace_cut_ready s sk (readyOf s sk tree mark) i x j h).2.2
  have e : ∃ fs, LogCap.ScanAt (entryOf s sk x) (tree x) (hashOf x) (mark x) fs i j.val
      (cutState s sk tree mark i x) := hr
  unfold fsAt
  rw [h]
  simp only [dif_pos e]
  exact Classical.choose_spec e

#print axioms onClass_eq
#print axioms keyed_apply
#print axioms sampleTrace_setup
#print axioms fsAt_scanAt

end
end Alias29.U2752.LogCap.Price

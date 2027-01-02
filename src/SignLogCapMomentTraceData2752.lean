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
* `readAt`, `keyRead`, `transcript`: the queries of the first `cutTime i` steps, the keygen
  queries of `top`, and the table revealed at both, `D → Option (BitVec 256)`.
* `keyView`, `keyedView`, `keyView_const`, `keyedView_onClass`: the keygen answers, functions of
  them, their constancy on transcript classes (via `calls_on_calls`).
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

section Congr
variable {z tr : MachineState} {h h' : Hash} {mk : Mark}

theorem saved_congr {s : MachineState} (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z)))
    (d : Signer.Scan.Saved z h s) : Signer.Scan.Saved z h' s where
  message := d.message
  lo := by rw [← e]; exact d.lo
  hi := by rw [← e]; exact d.hi
  limits := d.limits

theorem carry_congr {s : MachineState} (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z)))
    (d : LogCap.Carry z tr h mk s) : LogCap.Carry z tr h' mk s where
  saved := saved_congr e d.saved
  table := d.table
  tokens := d.tokens
  path := d.path
  high := d.high
  seed := d.seed
  counts := d.counts
  stored := d.stored
  pads := d.pads

theorem scanAt_congr {fs : History Place} {i j : ℕ} {s : MachineState}
    (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z))) (d : LogCap.ScanAt z tr h mk fs i j s) :
    LogCap.ScanAt z tr h' mk fs i j s where
  live := d.live
  order := d.order
  pc := d.pc
  header := d.header
  lo := by rw [← e]; exact d.lo
  hi := by rw [← e]; exact d.hi
  ix := d.ix
  bound := d.bound
  paid := d.paid
  length := d.length
  both := d.both
  target := d.target
  carry := carry_congr e d.carry

end Congr

/-- The seed reply as a constant hash: `ScanAt` reads the hash only at the seed. -/
def seedHash (x : Sample D) : Hash := fun _ => hashOf x (SaltWire.seed (entryOf s sk x))

/-- Failure history of a `ScanAt` at a live cut (empty otherwise), chosen over the seed reply
alone, so that it is a function of the entry, the witness data, the seed reply and the cut state. -/
def fsAt (i : ℕ) (x : Sample D) : History Place :=
  match liveAt s sk tree mark i x with
  | none => []
  | some j =>
    if h : ∃ fs, LogCap.ScanAt (entryOf s sk x) (tree x) (seedHash s sk x) (mark x) fs i j.val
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

/-- The queries of the keygen tree computation `top` under the sample hash. -/
def keyRead {α : Type} (top : OracleComp HashSpec α) (x : Sample D) : List Query :=
  Uniform2752.Asked.calls (hashOf x) top

/-- The revealed keygen answers. -/
def keyView {α : Type} (top : OracleComp HashSpec α) (x : Sample D) : D → Option (BitVec 256) :=
  fun q => if (q : Query) ∈ keyRead top x then some (x.2 q) else none

/-- The revealed table through cut `i`: the reply at each coordinate of `D` read by the keygen
tree computation `top` or by the sign run before cut `i`. -/
def transcript {α : Type} (top : OracleComp HashSpec α) (i : ℕ) (x : Sample D) :
    D → Option (BitVec 256) :=
  fun q => if (q : Query) ∈ readAt s sk tree mark i x ∨ (q : Query) ∈ keyRead top x
    then some (x.2 q) else none

/-- The concrete trace on `Sample D`, for any `inner`. -/
def sampleTrace (inner : ℕ → Level → Fin 3 → ℝ) : Trace (Sample D) :=
  ⟨feeAt s sk tree mark, liveAt s sk tree mark, kindAt s sk tree mark, inner⟩

/-- The concrete trace at a fixed message, on `D → BitVec 256`. -/
def msgTrace (m : Message) (inner : ℕ → Level → Fin 3 → ℝ) : Trace (D → BitVec 256) :=
  ⟨fun i g => feeAt s sk tree mark i (m, g), fun i g => liveAt s sk tree mark i (m, g),
    fun i g => kindAt s sk tree mark i (m, g), inner⟩

/-- A sample function read from the message and the revealed keygen answers (CERT.3.2.K): the
instantiation of the witness data `tree` and `mark`. -/
def keyedView {α β : Type} (f : Message → (D → Option (BitVec 256)) → β)
    (top : OracleComp HashSpec α) : Sample D → β :=
  fun x => f x.1 (keyView top x)

/-- Two hashes that agree on the calls of one run make the same calls. -/
theorem calls_on_calls {α : Type} (h t : Hash) (p : OracleComp HashSpec α)
    (agree : ∀ q ∈ Uniform2752.Asked.calls h p, t q = h q) :
    Uniform2752.Asked.calls t p = Uniform2752.Asked.calls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    have hq : t q = h q := agree q (List.mem_cons_self ..)
    change q :: Uniform2752.Asked.calls t (k (t q)) = q :: Uniform2752.Asked.calls h (k (h q))
    rw [hq, ih (h q) fun r hr => agree r (List.mem_cons_of_mem _ hr)]

/-- The reply at a coordinate of `D` is the sample's value there. -/
theorem hashOf_mem {x : Sample D} (q : D) : hashOf x q = x.2 q := by
  unfold hashOf
  simp [extend, q.2]

/-- Off `D` the sample hash answers `0`. -/
theorem hashOf_out {x : Sample D} {q : Query} (hq : q ∉ D) : hashOf x q = 0 := by
  unfold hashOf
  simp [extend, hq] <;> rfl

/-- The keygen view is constant on transcript classes. -/
theorem keyView_const {α : Type} (top : OracleComp HashSpec α) {i : ℕ} {x y : Sample D}
    (e : transcript s sk tree mark top i x = transcript s sk tree mark top i y) :
    keyView top x = keyView top y := by
  have agreeD : ∀ q : D, (q : Query) ∈ keyRead top x → y.2 q = x.2 q := by
    intro q hq
    have ex := congrFun e q
    unfold transcript at ex
    rw [if_pos (Or.inr hq)] at ex
    by_cases hy : (q : Query) ∈ readAt s sk tree mark i y ∨ (q : Query) ∈ keyRead top y
    · rw [if_pos hy] at ex
      exact (Option.some.inj ex).symm
    · rw [if_neg hy] at ex
      cases ex
  have agree : ∀ q ∈ Uniform2752.Asked.calls (hashOf x) top, hashOf y q = hashOf x q := by
    intro q hq
    by_cases hD : q ∈ D
    · calc hashOf y q = y.2 ⟨q, hD⟩ := hashOf_mem (x := y) ⟨q, hD⟩
        _ = x.2 ⟨q, hD⟩ := agreeD ⟨q, hD⟩ hq
        _ = hashOf x q := (hashOf_mem (x := x) ⟨q, hD⟩).symm
    · rw [hashOf_out hD, hashOf_out hD]
  have ek : keyRead top y = keyRead top x := calls_on_calls (hashOf x) (hashOf y) top agree
  funext q
  unfold keyView
  rw [ek]
  by_cases hq : (q : Query) ∈ keyRead top x
  · rw [if_pos hq, if_pos hq, agreeD q hq]
  · rw [if_neg hq, if_neg hq]

theorem keyedView_const {α β : Type} (f : Message → (D → Option (BitVec 256)) → β)
    (top : OracleComp HashSpec α) {i : ℕ} {x y : Sample D}
    (e : transcript s sk tree mark top i x = transcript s sk tree mark top i y) (hm : x.1 = y.1) :
    keyedView f top x = keyedView f top y := by
  unfold keyedView
  rw [hm, keyView_const s sk tree mark top e]

/-- A function of the sample read on a transcript class `c` (`dflt` on an empty class). -/
def onClass {H T α : Type} (τ : H → T) (f : H → α) (dflt : α) (c : T) : α :=
  haveI := Classical.propDecidable (∃ y, τ y = c)
  if h : ∃ y, τ y = c then f (Classical.choose h) else dflt

theorem onClass_eq {H T α : Type} (τ : H → T) (f : H → α) (dflt : α) {y : H}
    (hconst : ∀ y', τ y' = τ y → f y' = f y) : onClass τ f dflt (τ y) = f y := by
  unfold onClass
  rw [dif_pos ⟨y, rfl⟩]
  exact hconst _ (Classical.choose_spec (⟨y, rfl⟩ : ∃ y', τ y' = τ y))

/-- A keyed-view function read on the transcript class of `g` at message `m` is its value at
`(m, g)`: the class data of `tree` and `mark` agree with the sample by construction. -/
theorem keyedView_onClass {α β : Type} (f : Message → (D → Option (BitVec 256)) → β)
    (top : OracleComp HashSpec α) (m : Message) (i : ℕ) (dflt : β) (g : D → BitVec 256) :
    onClass (fun g' => transcript s sk tree mark top i ((m, g') : Sample D))
        (fun g' => keyedView f top ((m, g') : Sample D)) dflt
        (transcript s sk tree mark top i ((m, g) : Sample D)) =
      keyedView f top ((m, g) : Sample D) :=
  onClass_eq _ _ _ fun _ e => keyedView_const s sk tree mark f top e rfl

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
  have e0 : ∃ fs, LogCap.ScanAt (entryOf s sk x) (tree x) (hashOf x) (mark x) fs i j.val
      (cutState s sk tree mark i x) := hr
  have hs : @Eq (BitVec 256) (hashOf x (SaltWire.seed (entryOf s sk x)))
      (seedHash s sk x (SaltWire.seed (entryOf s sk x))) := rfl
  have e : ∃ fs, LogCap.ScanAt (entryOf s sk x) (tree x) (seedHash s sk x) (mark x) fs i j.val
      (cutState s sk tree mark i x) := e0.imp fun _ d => scanAt_congr hs d
  unfold fsAt
  rw [h]
  simp only [dif_pos e]
  exact scanAt_congr hs.symm (Classical.choose_spec e)

#print axioms scanAt_congr
#print axioms onClass_eq
#print axioms calls_on_calls
#print axioms hashOf_mem
#print axioms hashOf_out
#print axioms keyView_const
#print axioms keyedView_const
#print axioms keyedView_onClass
#print axioms sampleTrace_setup
#print axioms fsAt_scanAt

end
end Alias29.U2752.LogCap.Price

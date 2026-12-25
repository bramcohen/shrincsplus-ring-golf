import Uniform2752GiveUpSigning
import Uniform2752TraceImage

/-! DRAFT, not compiled (no toolchain). Image-free half of E46h / E46l / E46m.

`CandidateImage` lists exactly what the proofs below consume from the (not yet existing) 2,752
signer image; the future concrete image only has to inhabit it. Nothing here mentions 2^25, 2^119
or a numeric price: `fuel` and `slots` are abstract (the concrete image sets `fuel := 2^25`,
`slots := 26`), the only numerals are the loader bounds `2^64` carried as fields.

Proved from the fields:
* `run_of_image`, `joint_cover_of_image`: the `cover` argument of `Signing.joint` (E46h), and the
  `run` argument of `Signing.run_failure_le`, from per-block `BodiesT` and the head prefix;
* `calls_of_image`: the machine trace of the whole counter run is `Asked.calls` of the seeded loop
  (via `trace_end_calls`), the bridge for later reads-arguments;
* `outside_of_image` (E46l): a `RunReach` whose `outside_full` is DERIVED from `outside_fail` and
  the success zone (case split on the visit's outcome);
* `family_of_image` (E46m): `VisitReads` from the salt-window field, converting salt arithmetic to
  `index` with `stream_index`.

Not covered here (image or later task): `fresh_visit`, `Loaded`, the four `PaidFacts2` fields,
`Gate.sep`/`inBase` beyond `key_of_image`. -/

namespace Uniform2752.GiveUp.ImageAbstract
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752 Alias29.U2752.SignLoop Alias29.Images.StartupGuard
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Lift a set of queries to a set of table coordinates. -/
def liftSet (D : Finset Query) (S : Set Query) : Set D := {d | d.val ∈ S}

theorem mem_liftSet {D : Finset Query} {S : Set Query} {q : Query} (hq : q ∈ D) :
    (⟨q, hq⟩ : D) ∈ liftSet D S ↔ q ∈ S := Iff.rfl

/-- What the proofs consume from the signer image. The signer is `sub.run .sign (sk,m)` with key
event `lost`; the job is `job mark visit`; `fuel`, `slots` are the loop budgets. -/
structure CandidateImage {Out : Type} (sub : Submission) (sk : SecretKey) (m : Message)
    (lost : OracleComp HashSpec Bool) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (fuel slots : ℕ) where
  -- A. Machine side (feeds `Counter.Run`, hence the `cover` of `Signing.joint`).
  /-- the cycle and compression plan of the image -/
  plan : Alias29.U2752.SignLoop.Plan
  /-- both counters start positive -/
  fuel_pos : 0 < fuel
  slots_pos : 0 < slots
  /-- the paid counter fits a machine word -/
  slots_fits : slots < 2^64
  /-- the attempt index fits a machine word (needed by `stream_index`) -/
  fuel_len : fuel ≤ 2^64
  /-- the four-cycle reserve shared by all scans and attempts -/
  reserve : 4 ≤ plan.ordinary.finish
  /-- strict room below the instruction limit (excludes the unfinished exit) -/
  room : plan.cycles fuel slots < CYCLE_LIMIT
  /-- the machine invariant at the start of a visit, per hash and abstract history -/
  ready : Hash → History Digest.Place → MachineState → Prop
  /-- the setup reaches the first visit with counters zeroed, outside the key event -/
  head : ∀ h : Hash, evalWithAnswerFn h lost = false →
    Alias29.U2752.SignLoop.Counter.Prefix (sub.image .sign) h
      (fun u => ready h [] u ∧ Alias29.U2752.SignLoop.Counter.regs.start fuel u)
      (initialState sub .sign (sk,m)) plan.blocks.entry plan.ordinary.entry
  /-- every visit block issues exactly the queries `issuedOf`, within the priced budgets -/
  bodies : ∀ h : Hash, evalWithAnswerFn h lost = false →
    Alias29.U2752.SignLoop.Counter.BodiesT (sub.image .sign) h plan fuel slots
      (Uniform2752.Loop.visitAt (job mark visit) m
        (SaltWire.start (h (SaltWire.seed (initialState sub .sign (sk,m))))) fuel h)
      (ready h)
      (fun n _ fs => Uniform2752.Loop.issuedOf (job mark visit) m
        (SaltWire.start (h (SaltWire.seed (initialState sub .sign (sk,m))))) fuel h n fs)
  -- B. Reads of the visit (feed `RunReach` and `Gate.family`).
  /-- coordinates held fixed from the start (the key event, for a signer) -/
  baseQ : Set Query
  /-- where a visit at `p` that stops at `st` reads outside the message family -/
  footQ : Digest.Place → Stage → Set Query
  /-- where a visit at `p` that issues reads outside the message family -/
  okQ : Digest.Place → Set Query
  /-- a run that stops at `st` calls outside the message family only inside `footQ p st` -/
  fail_reads : ∀ (h : Hash) (salt : Salt) (a : BitVec 256) (p : Digest.Place) (st : Stage)
    (q : Query), evalWithAnswerFn h (visit salt a p) = Sum.inl st →
    q ∈ Uniform2752.Asked.calls h (visit salt a p) →
    q ∉ Set.range (SaltWire.message (initialState sub .sign (sk,m))) → q ∈ footQ p st
  /-- a run that issues calls outside the message family only inside `okQ p` -/
  ok_reads : ∀ (h : Hash) (salt : Salt) (a : BitVec 256) (p : Digest.Place) (b : Out)
    (q : Query), evalWithAnswerFn h (visit salt a p) = Sum.inr b →
    q ∈ Uniform2752.Asked.calls h (visit salt a p) →
    q ∉ Set.range (SaltWire.message (initialState sub .sign (sk,m))) → q ∈ okQ p
  /-- outside the key event, a visit of attempt `n` reads message-family queries only at
  the salts `start (h seed) + j` with `j < fuel - n` (the entries already revealed), for every
  digest and place -/
  window : ∀ h : Hash, evalWithAnswerFn h lost = false → ∀ n < fuel,
    ∀ (a : BitVec 256) (p : Digest.Place),
    ∀ q ∈ footprint (liftM (visit (nonce (SaltWire.start
        (h (SaltWire.seed (initialState sub .sign (sk,m))))) fuel n) a p) :
        OracleComp World (Stage ⊕ Out)),
      q ∈ Set.range (SaltWire.message (initialState sub .sign (sk,m))) →
      ∃ j : ℕ, j < fuel - n ∧ q = SaltWire.message (initialState sub .sign (sk,m))
        (SaltWire.start (h (SaltWire.seed (initialState sub .sign (sk,m)))) + (j : Salt))
  -- C. The key event (feeds `Signing.sep`, `Gate.inBase`).
  key_sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
    q ∉ Set.range (SaltWire.message (initialState sub .sign (sk,m)))
  key_in_base : ∀ q ∈ footprint (liftM lost : OracleComp World Bool), q ∈ baseQ

variable {Out : Type} {sub : Submission} {sk : SecretKey} {m : Message}
  {lost : OracleComp HashSpec Bool} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {fuel slots : ℕ}

/-- The footprint of every outcome: a failed stage, or success. -/
def CandidateImage.fullQ (I : CandidateImage sub sk m lost mark visit fuel slots)
    (p : Digest.Place) : Set Query :=
  {q | (∃ st, q ∈ I.footQ p st) ∨ q ∈ I.okQ p}

theorem CandidateImage.mem_fullQ (I : CandidateImage sub sk m lost mark visit fuel slots)
    {p : Digest.Place} {q : Query} :
    q ∈ I.fullQ p ↔ (∃ st, q ∈ I.footQ p st) ∨ q ∈ I.okQ p := Iff.rfl

/-! ### E46h: the cover of `Signing.joint` -/

/-- The counter run of the machine, from the per-block hypotheses, outside the key event. -/
theorem run_of_image (I : CandidateImage sub sk m lost mark visit fuel slots) {h : Hash}
    (hl : evalWithAnswerFn h lost = false) :
    Alias29.U2752.SignLoop.Counter.Run (sub.image .sign) h I.plan fuel slots
      (Uniform2752.Loop.visitAt (job mark visit) m
        (SaltWire.start (h (SaltWire.seed (initialState sub .sign (sk,m))))) fuel h) []
      (initialState sub .sign (sk,m)) where
  scans := I.fuel_pos
  paid := I.slots_pos
  fits := I.slots_fits
  reserve := I.reserve
  paths := ⟨I.ready h, I.head h hl,
    Alias29.U2752.SignLoop.Counter.BodiesT.toBodies (I.bodies h hl)⟩

/-- The `cover` argument of `Signing.joint`: outside the key event, a sign run without output
means the seeded loop gives up. -/
theorem joint_cover_of_image (I : CandidateImage sub sk m lost mark visit fuel slots) :
    ∀ h : Hash, evalWithAnswerFn h lost = false →
      (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none →
      Uniform2752.RetryPrefix.gaveUp (job mark visit) m (initialState sub .sign (sk,m))
        fuel slots h = true := by
  intro h hl failed
  exact (Alias29.U2752.SignLoop.Counter.Run.loop_iff (J := job mark visit) (sk := sk) (m := m)
    (run_of_image I hl) I.room).mp failed

/-- The bound for the concrete budgets, from a `Signing` frame and the image. -/
theorem run_failure_le_of_image
    (I : CandidateImage sub sk m lost mark visit (2^25) 26)
    (frame : Uniform2752.RetryPrefix.Signing sub sk m lost (job mark visit) (2^25) 26)
    (key : sub.layout.secretKey = 0) (addr : sub.layout.message = 48)
    (valid : LayoutValid sub.layout sub.sizes (sub.image .sign))
    (small : (sub.image .sign).byteSize < MAX_PROGRAM_BYTES) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395 :=
  _root_.Uniform2752.RetryPrefix.Signing.run_failure_le (frame := frame) (key := key)
    (addr := addr) (valid := valid) (small := small)
    (run := fun h hl => run_of_image I hl) (room := I.room)

/-- The machine trace of the whole counter run is the queries of the seeded loop, in order. -/
theorem calls_of_image (I : CandidateImage sub sk m lost mark visit fuel slots) {h : Hash}
    (hl : evalWithAnswerFn h lost = false) {u : MachineState}
    (hu : I.ready h [] u ∧ Alias29.U2752.SignLoop.Counter.regs.start fuel u) :
    ∃ tr, Alias29.U2752.SignLoop.Counter.TEnd (sub.image .sign) h
        (exhausted (Uniform2752.Loop.visitAt (job mark visit) m
          (SaltWire.start (h (SaltWire.seed (initialState sub .sign (sk,m))))) fuel h)
          fuel slots [] (fun _ => ())) u tr ∧
      tr = Uniform2752.Asked.calls h (Uniform2752.Loop.loop (job mark visit) m
        (SaltWire.start (h (SaltWire.seed (initialState sub .sign (sk,m))))) fuel slots fuel 0 []) := by
  obtain ⟨ok, scan, limit, used⟩ := hu
  exact Alias29.U2752.SignLoop.Counter.trace_end_calls (I.bodies h hl) I.slots_fits I.fuel_pos
    I.slots_pos ok (by simp [Alias29.U2752.SignLoop.Registers.left, scan, limit, used])

/-! ### E46l: `outside_fail` / `outside_full` -/

/-- The `RunReach` of the image on any table `D`. `full p` is the union of the failure zones and
the success zone, so `outside_full` is a case split, not a field. -/
def runReach_of_image (I : CandidateImage sub sk m lost mark visit fuel slots)
    (D : Finset Query) :
    RunReach (D := D) (initialState sub .sign (sk,m)) visit where
  base := liftSet D I.baseQ
  foot := fun p st => liftSet D (I.footQ p st)
  full := fun p => liftSet D (I.fullQ p)
  outside_fail := by
    intro h salt a p st q hev hq hnm hqD
    exact (mem_liftSet hqD).mpr (I.fail_reads h salt a p st q hev hq hnm)
  outside_full := by
    intro h salt a p q hq hnm hqD
    refine (mem_liftSet hqD).mpr (I.mem_fullQ.mpr ?_)
    rcases hv : evalWithAnswerFn h (visit salt a p) with st | b
    · exact Or.inl ⟨st, I.fail_reads h salt a p st q hv hq hnm⟩
    · exact Or.inr (I.ok_reads h salt a p b q hv hq hnm)

/-- Statement form of E46l: the two fields of `RunReach`, for any table. -/
theorem outside_of_image (I : CandidateImage sub sk m lost mark visit fuel slots)
    (D : Finset Query) :
    ∃ R : RunReach (D := D) (initialState sub .sign (sk,m)) visit,
      R.base = liftSet D I.baseQ ∧ (∀ p st, R.foot p st = liftSet D (I.footQ p st)) ∧
      (∀ p, R.full p = liftSet D (I.fullQ p)) :=
  ⟨runReach_of_image I D, rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- `Signing.sep` and `Gate.inBase` for the base of `runReach_of_image`. -/
theorem key_of_image (I : CandidateImage sub sk m lost mark visit fuel slots)
    (D : Finset Query) :
    (∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      q ∉ Set.range (SaltWire.message (initialState sub .sign (sk,m)))) ∧
    (∀ q ∈ footprint (liftM lost : OracleComp World Bool), ∀ hq : q ∈ D,
      (⟨q, hq⟩ : D) ∈ (runReach_of_image I D).base) :=
  ⟨I.key_sep, fun q hq hqD => (mem_liftSet hqD).mpr (I.key_in_base q hq)⟩

/-! ### E46m: `family` -/

/-- `Gate.family` / `Signing.reads`: outside the key event the visit reads only revealed
window entries. -/
theorem family_of_image (I : CandidateImage sub sk m lost mark visit fuel slots) {h : Hash}
    (hl : evalWithAnswerFn h lost = false) :
    Uniform2752.Loop.VisitReads (job mark visit) (initialState sub .sign (sk,m)) fuel h := by
  intro n hn a p q hq mem
  obtain ⟨j, hj, e⟩ := I.window h hl n hn a p q hq mem
  refine ⟨j, hj, ?_⟩
  rw [e]
  unfold SaltWire.index
  exact (SaltWire.stream_index I.fuel_len (initialState sub .sign (sk,m))
    (h (SaltWire.seed (initialState sub .sign (sk,m)))) ⟨j, by omega⟩).symm

#print axioms run_of_image
#print axioms joint_cover_of_image
#print axioms run_failure_le_of_image
#print axioms calls_of_image
#print axioms runReach_of_image
#print axioms outside_of_image
#print axioms key_of_image
#print axioms family_of_image
end
end Uniform2752.GiveUp.ImageAbstract

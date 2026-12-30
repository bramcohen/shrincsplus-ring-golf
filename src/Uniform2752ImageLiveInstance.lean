import Uniform2752ImageLive
import LegacyImages2752
import SignImagePlan2752

/-!
# Item 17e: the `LiveImage` instance at the earlier 2,752 submission `legacy2752`

Statement. `image2752 I : LiveImage legacy2752 sk m lost mark visit (2^25) 26` (with
`legacy2752.image .sign = Signer.image`, the 72,816-byte image of `SignImage2752`; since 29 Dec
`images2752` carries `SignerLog.image`, so this instance is stated on `legacy2752`), built from
the named inputs `I : Inputs sk m lost mark visit`. Counter-free `LiveImage` is used rather than
`CandidateImage`, because the 2,752 signer keeps its PAID count in memory, not in the counter
registers x18–x20 that `CandidateImage.head`/`bodies` assume (docs/SignerImage2752Run.md;
`Uniform2752SignLive` header).

Proved fields:
* `fuel_pos`, `slots_pos`, `slots_fits`, `fuel_len`: `Signer.Plan.counters`;
* `plan := Signer.Plan.plan finish attB attO`, `room`: `Signer.Plan.room` from the three price
  inputs;
* read sets, chosen as the actual sets (the images of the reads, not `univ`):
  `footQ p st` is the set of non-message queries that some run of `visit _ _ p` ending at `inl st`
  calls, `okQ p` the same for runs ending at `inr _`, and `baseQ` the footprint of `lost`.
  With these, `fail_reads`, `ok_reads` and `key_in_base` hold by definition.

Named inputs (`Inputs`), each needing a run of the image or a model of the visit:
* `finish`, `attB`, `attO` with `finish ≤ Alias29.Cycles.onceAux`, `attB ≤ Alias29.Cycles.attempt` and
  `attO ≤ Alias29.Cycles.attemptAux` (the image's attempt prices, T10);
* `machine`: outside the key event, a `LiveMachine` of `Signer.image` for the seeded 2,752 loop
  (setup prefix to the first live state, each visit body, the exit);
* `window`: the salt-window reads of the visit;
* `key_sep`: the key event reads no message-family query.
`visit`, `lost`, `mark` and `Out` are parameters: main has no OracleComp model of a 2,752 visit.

Joint satisfiability of `Inputs`: the price inputs hold at the reference prices
(`finish := 4`, `attB := Alias29.Cycles.attempt`, `attO := Alias29.Cycles.attemptAux`, as in `reference_limits`).
`machine`, `window` and `key_sep` are claims about the real image and visit; they are also
satisfied, degenerately, at `lost := pure true` (no hash is outside the key event, and
`pure` has empty footprint), so the structure is not contradictory. The intended witness is the
real image.

Side theorem `loader_2752`: the four loader facts of `initial_inputs` (key offset 0, message offset
48, layout valid, image small) hold for `legacy2752`, from `Admission2752.layout` and
`Signer.layout_ok`/`Signer.size_lt_limit`; so `run_failure_2752` is `run_failure_le_of_live` at
the instance with only the `Signing` frame left.
-/

namespace Uniform2752.GiveUp.ImageLiveInstance
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752 Alias29.U2752.SignLoop Alias29.Images.StartupGuard
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open Uniform2752.GiveUp.ImageLive (LiveImage)
open Alias29.U2752.SignLoop.Live (LiveMachine)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- The 2,752 submission's sign image is `Signer.image`. -/
theorem sign_image : legacy2752.image .sign = Signer.image := rfl

/-- The named inputs of the instance: the image's attempt prices, its machine run, and two read
facts of the visit model. -/
structure Inputs {Out : Type} (sk : SecretKey) (m : Message)
    (lost : OracleComp HashSpec Bool) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)) where
  finish : ℕ
  attB : ℕ
  attO : ℕ
  hf : finish ≤ Alias29.Cycles.onceAux
  hb : attB ≤ Alias29.Cycles.attempt
  ho : attO ≤ Alias29.Cycles.attemptAux
  machine : ∀ h : Hash, evalWithAnswerFn h lost = false →
    LiveMachine (legacy2752.image .sign) h (Signer.Plan.plan finish attB attO) (2^25) 26
      (Uniform2752.Loop.visitAt (job mark visit) m
        (SaltWire.start (h (SaltWire.seed (initialState legacy2752 .sign (sk,m))))) (2^25) h)
      (fun n _ fs => Uniform2752.Loop.issuedOf (job mark visit) m
        (SaltWire.start (h (SaltWire.seed (initialState legacy2752 .sign (sk,m))))) (2^25) h n fs)
      [] (initialState legacy2752 .sign (sk,m))
  window : ∀ h : Hash, evalWithAnswerFn h lost = false → ∀ n < 2^25,
    ∀ (a : BitVec 256) (p : Digest.Place),
    ∀ q ∈ footprint (liftM (visit (nonce (SaltWire.start
        (h (SaltWire.seed (initialState legacy2752 .sign (sk,m))))) (2^25) n) a p) :
        OracleComp World (Stage ⊕ Out)),
      q ∈ Set.range (SaltWire.message (initialState legacy2752 .sign (sk,m))) →
      ∃ j : ℕ, j < 2^25 - n ∧ q = SaltWire.message (initialState legacy2752 .sign (sk,m))
        (SaltWire.start (h (SaltWire.seed (initialState legacy2752 .sign (sk,m)))) + (j : Salt))
  key_sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
    q ∉ Set.range (SaltWire.message (initialState legacy2752 .sign (sk,m)))

variable {Out : Type} {sk : SecretKey} {m : Message}
  {lost : OracleComp HashSpec Bool} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- The actual fail-read set: non-message queries called by some run of `visit _ _ p` that stops
at `st`. -/
def footSet (sk : SecretKey) (m : Message)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (p : Digest.Place) (st : Stage) : Set Query :=
  {q | ∃ (h : Hash) (salt : Salt) (a : BitVec 256),
    evalWithAnswerFn h (visit salt a p) = Sum.inl st ∧
    q ∈ Uniform2752.Asked.calls h (visit salt a p) ∧
    q ∉ Set.range (SaltWire.message (initialState legacy2752 .sign (sk,m)))}

/-- The actual issue-read set: non-message queries called by some run of `visit _ _ p` that
issues. -/
def okSet (sk : SecretKey) (m : Message)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (p : Digest.Place) : Set Query :=
  {q | ∃ (h : Hash) (salt : Salt) (a : BitVec 256) (b : Out),
    evalWithAnswerFn h (visit salt a p) = Sum.inr b ∧
    q ∈ Uniform2752.Asked.calls h (visit salt a p) ∧
    q ∉ Set.range (SaltWire.message (initialState legacy2752 .sign (sk,m)))}

/-- The actual base set: the footprint of the key event. -/
def baseSet (lost : OracleComp HashSpec Bool) : Set Query :=
  {q | q ∈ footprint (liftM lost : OracleComp World Bool)}

/-- Item 17e: the `LiveImage` of the 2,752 signer at `fuel = 2^25`, `slots = 26`. -/
def image2752 (I : Inputs sk m lost mark visit) :
    LiveImage legacy2752 sk m lost mark visit (2^25) 26 where
  plan := Signer.Plan.plan I.finish I.attB I.attO
  fuel_pos := Signer.Plan.counters.1
  slots_pos := Signer.Plan.counters.2.1
  slots_fits := Signer.Plan.counters.2.2.1
  fuel_len := Signer.Plan.counters.2.2.2
  room := Signer.Plan.room I.hf I.hb I.ho
  machine := I.machine
  baseQ := baseSet lost
  footQ := footSet sk m visit
  okQ := okSet sk m visit
  fail_reads := fun h salt a _ _ _ hev hq hnm => ⟨h, salt, a, hev, hq, hnm⟩
  ok_reads := fun h salt a _ b _ hev hq hnm => ⟨h, salt, a, b, hev, hq, hnm⟩
  window := I.window
  key_sep := I.key_sep
  key_in_base := fun _ hq => hq

theorem image2752_plan (I : Inputs sk m lost mark visit) :
    (image2752 I).plan = Signer.Plan.plan I.finish I.attB I.attO := rfl

theorem image2752_reads (I : Inputs sk m lost mark visit) :
    (image2752 I).baseQ = baseSet lost ∧ (image2752 I).footQ = footSet sk m visit ∧
      (image2752 I).okQ = okSet sk m visit := ⟨rfl, rfl, rfl⟩

/-- The loader facts of `initial_inputs` for the 2,752 submission. -/
theorem loader_2752 :
    legacy2752.layout.secretKey = 0 ∧ legacy2752.layout.message = 48 ∧
      LayoutValid legacy2752.layout legacy2752.sizes (legacy2752.image .sign) ∧
      (legacy2752.image .sign).byteSize < MAX_PROGRAM_BYTES :=
  ⟨rfl, rfl, Signer.layout_ok, Signer.size_lt_limit⟩

/-- `Loaded` at the 2,752 signing start state. -/
theorem loaded_2752 (sk : SecretKey) (m : Message) :
    Uniform2752.Loop.Loaded (initialState legacy2752 .sign (sk,m)) m :=
  (initial_inputs legacy2752 sk m loader_2752.1 loader_2752.2.1 loader_2752.2.2.1
    loader_2752.2.2.2).message

/-- Cost of the 2,752 sign run outside the key event, from the instance. -/
theorem cost_2752 (I : Inputs sk m lost mark visit) {h : Hash}
    (hl : evalWithAnswerFn h lost = false) :
    (evalWithAnswerFn h (legacy2752.run .sign (sk,m))).compressions ≤
        (Signer.Plan.plan I.finish I.attB I.attO).blocks.total (2^25) 26 ∧
      (evalWithAnswerFn h (legacy2752.run .sign (sk,m))).cycles ≤
        (Signer.Plan.plan I.finish I.attB I.attO).cycles (2^25) 26 :=
  ImageLive.cost_of_live (image2752 I) hl

/-- The joint failure bound of the 2,752 signer: only the `Signing` frame is left. -/
theorem run_failure_2752 (I : Inputs sk m lost mark visit)
    (frame : Uniform2752.RetryPrefix.Signing legacy2752 sk m lost (job mark visit) (2^25) 26) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (legacy2752.run .sign (sk,m)))] ≤
        (1 : ENNReal) / 2^395 :=
  ImageLive.run_failure_le_of_live (image2752 I) frame loader_2752.1 loader_2752.2.1
    loader_2752.2.2.1 loader_2752.2.2.2

#print axioms sign_image
#print axioms image2752
#print axioms image2752_plan
#print axioms image2752_reads
#print axioms loader_2752
#print axioms loaded_2752
#print axioms cost_2752
#print axioms run_failure_2752
end
end Uniform2752.GiveUp.ImageLiveInstance

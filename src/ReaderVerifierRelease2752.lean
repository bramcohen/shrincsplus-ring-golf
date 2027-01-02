import ReaderReleaseRows2752
import ReaderReleaseTrace2752
import VerifierTyped2752

/-! One actual accepted replay for both grid obligations. Machine and
Installed below are the named trace and physical inputs of ReaderVerifierRelease2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.U2752 (size)
open _root_.Alias29.U2752.Verifier.Reference (Decoded candidate)
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2754.DigestP (Point)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab msg chosen)
open Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P (StepsAt PacketsAt event)
open Short2755.Primary.RootGame.Alias29.Event (Ends tables_and_ends)
open Uniform2752.Reader.Program (queryList)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Channel Channel.Live
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
noncomputable section
attribute [local irreducible] msg

variable {h : Hash} {sk : SecretKey} {m : Message} {pk : PublicKey} {pg : Programs size}
    {d : Decoded h m} {es : History size} {need : Query → Prop}
    {P : _root_.Alias29.U2754.DigestP.Point} {xs : List Answer} {y : Answer} {E : Prop}

abbrev LogEntry (sz : Sizes) := (a : Message) × (SigningSpec sz).Range a

def saltOf (d : Decoded h m) : Short2755.Primary.RootGame.Counter92.Salt := (d.fields.salt.val : Nat)

def Read (h : Hash) (es : History size) (q : Query) := Event.read q (h q) ∈ es

/-- The trace supplier chooses d from the actual winning replay and
transports the passing execution's named query list to the capped program. -/
structure Machine (pg : Programs size) (sk : SecretKey) (h : Hash) (m : Message)
    (pk : PublicKey) (d : Decoded h m) (es : History size) (need : Query → Prop)
    (log : SigningLog size) : Prop where
  accepted : candidate h d.digest d.fields pk = some pk
  novel : ¬ log.Contains m d.encode
  issues : ∀ v, Event.issue m v ∈ es → (⟨m,v⟩ : LogEntry size) ∈ log
  answers : ∀ v, (⟨m,v⟩ : LogEntry size) ∈ log → v = evalWithAnswerFn h (pg .sign (sk,m))
  message : need (msg (saltOf d) m)
  calls : ∀ q, need q → q ∈ queryList h (pg .verify (m,pk,d.encode))
  transfer : ∀ q, Event.read q (h q) ∈ (Raw.eval h pg sk
    (hashTree (fun _ => Raw.done false) (pg .verify (m,pk,d.encode)))).2.2 → Read h es q

variable {log : SigningLog size}

theorem Machine.actual (f : Machine pg sk h m pk d es need log) :
    ∀ q, need q → Read h es q :=
  fun q n => f.transfer q (read_of_list pg sk _ q (f.calls q n))

/-- Physical field equalities after sibling recovery. The lower marks
and guard come from the same row induction that proves coverage. -/
structure Fields {k : Fin 4} (w v : _root_.Alias29.U2752.Wire.Sig2752 k) : Prop where
  salt : w.salt.val = v.salt.val
  guard : w.guard.val = v.guard.val
  mate : ∀ i : Fin 131, i.val < 46 → (w.marks i).val = (v.marks i).val
  upper : ∀ i : Fin 131, 46 ≤ i.val → (w.marks i).val = (v.marks i).val
  lastTip : w.lastTip.val = v.lastTip.val
  leafNonce : ∀ i, (w.leafNonce i).val = (v.leafNonce i).val
  ringNonce : w.ringNonce.val = v.ringNonce.val
  top : w.top.val = v.top.val
  leaf : ∀ i, (w.leaf i).val = (v.leaf i).val
  path : ∀ i, (w.path i).val = (v.path i).val

open _root_.Alias29.U2752.Wire (Sig2752 pack fields pack_toNat)

theorem same_bytes {k : Fin 4} {w v : Sig2752 k} (f : Fields w v) : pack w = pack v := by
  have marks : (fun i : Fin 131 => (w.marks i).val) = (fun i => (v.marks i).val) := by
    funext i
    exact (lt_or_ge i.val 46).elim (f.mate i) (f.upper i)
  have eq : _root_.Alias29.U2752.Wire.fields w = _root_.Alias29.U2752.Wire.fields v := by
    unfold _root_.Alias29.U2752.Wire.fields
    rw [f.salt,f.guard,marks,f.lastTip,funext f.leafNonce,f.ringNonce,f.top,
      funext f.leaf,funext f.path]
  apply BitVec.eq_of_toNat_eq
  rw [(pack_toNat w).1,(pack_toNat v).1,eq]

variable {g : Game _root_.Alias29.Digest.Answer} {r : Starts} {T : DigTab}

/-- Successful physical writer at an actual issue, with the terminal
field comparisons indexed by the particular verifier row endpoints. -/
def SameOpening (pg : Programs size) (sk : SecretKey) (d : Decoded h m)
    (es : History size) (g : Game _root_.Alias29.Digest.Answer) (r : Starts) (T : DigTab)
    (S : StepsAt P xs y) : Prop :=
  ∀ v, Event.issue m v ∈ es → Projection.chosen (config g) r T m = some (saltOf d) →
    ∃ w : Sig2752 (profileIndex d.digest),
      evalWithAnswerFn h (pg .sign (sk,m)) = some (pack w) ∧ (Ends S → Fields d.fields w)

theorem no_issue (f : Machine pg sk h m pk d es need log)
    {S : StepsAt P xs y} (same : SameOpening pg sk d es g r T S) (ends : Ends S) :
    ∀ v, Event.issue m v ∈ es → Projection.chosen (config g) r T m ≠ some (saltOf d) := by
  intro v hv hc
  have entry := f.issues v hv
  obtain ⟨w,hw,eq⟩ := same v hv hc
  have resp : v = some d.encode :=
    (f.answers v entry).trans (hw.trans (congrArg some (same_bytes (eq ends)).symm))
  exact f.novel ⟨⟨m,v⟩,entry,rfl,resp⟩

/-- Installed data are required only for this message, digest and history.
The upper reversal supplies start, table presence and the active place.
Lower packet rules use the actual history membership at each call. -/
structure Installed (pg : Programs size) (sk : SecretKey) (h : Hash) (m : Message)
    (d : Decoded h m) (es : History size) (need : Query → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (xs : List Answer) (y : Answer) (E : Prop)
    (g : Game _root_.Alias29.Digest.Answer) (r : Starts) (T : DigTab) where
  list_eq : xs = (historyCore (config g) r T es).sd
  answer_eq : y = (h (msg (saltOf d) m)).toFin
  present : (∀ q, need q → Read h es q) → T (saltOf d,m) = some y
  covered : Wide.Scan2754P.event P xs y → g.covered xs y
  alarm : Stopped.signal g (historyCore (config g) r T es) → E
  rows : (∀ q, need q → Read h es q) → PacketsAt P xs y need (Read h es)
  writer : ∀ actual : ∀ q, need q → Read h es q,
    SameOpening pg sk d es g r T ((rows actual).steps actual)

theorem localRun (f : Machine pg sk h m pk d es need log)
    (u : Installed pg sk h m d es need P xs y E g r T) :
    Nonempty (StepsAt P xs y) ∧ (Wide.Scan2754P.event P xs y → E) := by
  obtain ⟨steps,ends⟩ := tables_and_ends ((u.rows f.actual).steps f.actual)
  refine ⟨steps,fun ev => u.alarm ?_⟩
  have cov := u.covered ev
  rw [u.list_eq] at cov
  exact signal r T g es (z := saltOf d) (m := m) (w := h (msg (saltOf d) m))
    (f.actual _ f.message) (u.present f.actual) cov
    (no_issue f (u.writer f.actual) ends)

theorem release_pair {K : Type} (pg : Programs size) (sk : SecretKey) (h : Hash)
    (p : Service size (K × Coord)) (t : Raw size Bool) (x : K × Coord → Label)
    (N : Nat) (Kp Gen Fail E : Prop) (bad : Nat → Prop) (P : _root_.Alias29.U2754.DigestP.Point)
    (xs : List Answer) (y : Answer) (off : Fail → xs = [])
    (supply : Kp → ¬ Gen → (¬ ∃ j < N, bad j) →
      (∀ i ≤ N, real pg sk h p t i = Run p t x i) → ¬ Fail → ¬ E →
      let es := (Run p t x N).1.2
      ∃ m pk, ∃ d : Decoded h m, ∃ need log g r T, Machine pg sk h m pk d es need log ∧
        Nonempty (Installed pg sk h m d es need P xs y E g r T)) :
    StepsOff pg sk h p t x (fun _ => 1) Kp bad Gen False Fail False E P xs y N ∧
    (Kp → ¬ Gen → (¬ ∃ j < N, bad j) → (∀ i ≤ N, real pg sk h p t i = Run p t x i) →
      Wide.Scan2754P.event P xs y → E) := by
  constructor
  · intro kp _ ng nb ag _ nf _ ne
    obtain ⟨_,_,_,_,_,_,_,_,f,⟨u⟩⟩ := supply kp ng nb ag nf ne
    exact (localRun f u).1
  · intro kp ng nb ag ev
    by_cases fail : Fail
    · rw [off fail] at ev
      exact (event_nil P y ev).elim
    by_contra ne
    obtain ⟨_,_,_,_,_,_,_,_,f,⟨u⟩⟩ := supply kp ng nb ag fail ne
    exact ne ((localRun f u).2 ev)

#print axioms Machine.actual
#print axioms same_bytes
#print axioms no_issue
#print axioms localRun
#print axioms release_pair
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease

import Uniform2752ReaderProgram
import Uniform2754TransportBottomDriverLater
import Alias29ColumnSignal
import Alias29ColumnAftermath
import Alias29ColumnCheckOk

/-! Trace and issue witnesses at one actual history. Reverse chronological
order is essential for the induction. See ReaderVerifierRelease2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Projection
  (Dig DigTab Starts frame frame_msg msg chosen askHash askSign
   askHash_ok askSign_ok empty_unsigned from_honest)
open Uniform2754.Compiler.Channel
open Uniform2752.Reader.Program (queryList queryList_cons)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
noncomputable section
attribute [local irreducible] frame msg

variable {sz : Sizes} {h : Hash} {m : Message} {z : Salt}
    {y : _root_.Alias29.Digest.Answer}

theorem read_of_list {β : Type} (pg : Programs sz) (sk : SecretKey)
    (b : OracleComp HashSpec β) (q : Query) (hq : q ∈ queryList h b) :
    Event.read q (h q) ∈
      (Raw.eval h pg sk (hashTree (fun _ => Raw.done false) b)).2.2 := by
  induction b using OracleComp.inductionOn with
  | pure b => rw [Uniform2752.Reader.Program.queryList_pure] at hq; cases hq
  | query_bind r f ih =>
    rw [queryList_cons] at hq
    change Event.read q (h q) ∈ Event.read r (h r) ::
      (Raw.eval h pg sk (hashTree (fun _ => Raw.done false) (f (h r)))).2.2
    rcases List.mem_cons.mp hq with eq | he
    · subst q
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (h r) he)

variable (d : Dig) (r : Starts) (T : DigTab)

private def readCore (c : CoreState) : Option (Salt × Message) → CoreState
  | none => c
  | some p => askHash d r T p.1 p.2 c

def update (e : Event sz) (c : CoreState) : CoreState :=
  match e with
  | .issue n _ => askSign d r T n c
  | .read q _ => readCore d r T c (frame q)

def historyCore : History sz → CoreState
  | [] => emptyCore
  | e :: es => update d r T e (historyCore es)

private theorem read_later {c : CoreState} (hc : TInv d r T c) (opt : Option (Salt × Message)) :
    Later d r T c (readCore d r T c opt) := by
  cases opt with
  | none => exact Later.start hc
  | some p => exact hash_later p.1 p.2 hc

private theorem read_signed {c : CoreState} (hc : TInv d r T c) (opt : Option (Salt × Message))
    (hs : IsSignedAt (readCore d r T c opt) m z) : IsSignedAt c m z := by
  cases opt with
  | none => exact hs
  | some p => exact (askHash_ok d r T p.1 p.2 c hc).2.2.1 m z hs

theorem later (e : Event sz) {c : CoreState} (hc : TInv d r T c) :
    Later d r T c (update d r T e c) := by
  cases e with
  | issue n _ => exact sign_later n hc
  | read q _ => exact read_later d r T hc (frame q)

theorem valid (es : History sz) : TInv d r T (historyCore d r T es) := by
  induction es with
  | nil => exact tinv_empty d r T
  | cons e es ih => exact (later d r T e ih).valid

theorem signed (es : History sz) (hs : IsSignedAt (historyCore d r T es) m z) :
    ∃ v, Event.issue m v ∈ es ∧ chosen d r T m = some z := by
  induction es with
  | nil => exact (empty_unsigned m z hs).elim
  | cons e es ih =>
    have old (h0 : IsSignedAt (historyCore d r T es) m z) :
        ∃ v, Event.issue m v ∈ e :: es ∧ chosen d r T m = some z := by
      obtain ⟨v,hv,hc⟩ := ih h0
      exact ⟨v,List.mem_cons_of_mem _ hv,hc⟩
    have ok := valid d r T es
    cases e with
    | read q w =>
      exact old (read_signed d r T ok (frame q) hs)
    | issue n v =>
      rcases (askSign_ok d r T n _ ok).2.2 m z hs with h0 | ⟨rfl,hc⟩
      · exact old h0
      · exact ⟨v,List.mem_cons_self,hc⟩

theorem seen (es : History sz) {w : BitVec 256}
    (read : Event.read (msg z m) w ∈ es) (present : T (z,m) = some y) :
    (z,m,y) ∈ advSeen (historyCore d r T es) ∨ IsSignedAt (historyCore d r T es) m z := by
  induction es with
  | nil => cases read
  | cons e es ih =>
    have ok := valid d r T es
    rcases List.mem_cons.mp read with rfl | ht
    · have eq : historyCore d r T (Event.read (msg z m) w :: es) =
          askHash d r T z m (historyCore d r T es) :=
        congrArg (readCore d r T (historyCore d r T es)) (frame_msg z m)
      rw [eq]
      exact (askHash_ok d r T z m _ ok).2.2.2 y present
    · have growth := (later d r T e ok).grows
      exact (ih ht).imp (fun h0 => growth.seen _ h0) (fun h0 => growth.signed _ _ h0)

theorem signal (g : Game _root_.Alias29.Digest.Answer)
    (es : History sz) {w : BitVec 256}
    (read : Event.read (msg z m) w ∈ es) (present : T (z,m) = some y)
    (covered : g.covered (historyCore (config g) r T es).sd y)
    (noIssue : ∀ v, Event.issue m v ∈ es → chosen (config g) r T m ≠ some z) :
    Stopped.signal g (historyCore (config g) r T es) := by
  have no : ¬ IsSignedAt (historyCore (config g) r T es) m z := by
    intro hs
    obtain ⟨v,hv,hc⟩ := signed (config g) r T es hs
    exact noIssue v hv hc
  exact ⟨(z,m,y),(seen (config g) r T es read present).resolve_right no,
    fun hon => no (from_honest _ m z y hon),covered⟩

#print axioms read_of_list
#print axioms read_later
#print axioms read_signed
#print axioms later
#print axioms valid
#print axioms signed
#print axioms seen
#print axioms signal
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease

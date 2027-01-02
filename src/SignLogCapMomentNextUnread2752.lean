import Uniform2752AskedReads

/-! Causal replay through known requests, before an adaptive exchange.
See docs/reduction/SharedNextUnreadRequest2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

abbrev KnownAnswers := Query → Option (BitVec 256)

def KnownAnswers.Agrees (known : KnownAnswers) (h : Hash) : Prop :=
  ∀ q a, known q = some a → h q = a

def KnownAnswers.learn (known : KnownAnswers) (q : Query) (v : BitVec 256) : KnownAnswers :=
  Function.update known q (some v)

theorem KnownAnswers.learn_agrees {known : KnownAnswers} {h : Hash}
    (old : known.Agrees h) (q : Query) : (known.learn q (h q)).Agrees h := by
  intro r a reply
  by_cases same : r = q
  · subst r
    rw [KnownAnswers.learn,Function.update_self] at reply
    exact Option.some.inj reply
  · rw [KnownAnswers.learn,Function.update_of_ne same] at reply
    exact old r a reply

def nextUnread {α : Type} (known : KnownAnswers) (prog : OracleComp HashSpec α) : Option Query :=
  OracleComp.construct (fun _ => none) (fun q _ next =>
    match known q with
    | none => some q
    | some a => next a) prog

theorem nextUnread_spec {α : Type} (known : KnownAnswers) (h : Hash) (prog : OracleComp HashSpec α)
    (agree : known.Agrees h) :
    match nextUnread known prog with
    | none => ∀ q ∈ Uniform2752.Asked.calls h prog, known q = some (h q)
    | some q => ∃ pre tail, Uniform2752.Asked.calls h prog = pre ++ q :: tail ∧ known q = none ∧
        ∀ r ∈ pre, known r = some (h r) := by
  induction prog using OracleComp.inductionOn with
  | pure a =>
    change ∀ q ∈ ([] : List Query), known q = some (h q)
    intro q mem
    cases mem
  | query_bind q next ih =>
    change match (match known q with
      | none => some q
      | some a => nextUnread known (next a)) with
      | none => ∀ r ∈ q :: Uniform2752.Asked.calls h (next (h q)), known r = some (h r)
      | some r => ∃ pre tail, q :: Uniform2752.Asked.calls h (next (h q)) = pre ++ r :: tail ∧ known r = none ∧
          ∀ t ∈ pre, known t = some (h t)
    cases saved : known q with
    | none => exact ⟨[],_,rfl,saved,by intro r mem; cases mem⟩
    | some a =>
      have eq := agree q a saved
      subst a
      have tail := ih (h q)
      cases unread : nextUnread known (next (h q)) with
      | none =>
        rw [unread] at tail
        intro r mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact saved
        · exact tail r later
      | some r =>
        rw [unread] at tail
        obtain ⟨pre,rest,split,missing,knownPre⟩ := tail
        refine ⟨q::pre,rest,congrArg (List.cons q) split,missing,?_⟩
        intro t mem
        rcases List.mem_cons.mp mem with rfl | earlier
        · exact saved
        · exact knownPre t earlier

def freshRequests (h : Hash) : KnownAnswers → List Query → List Query
  | _, [] => []
  | known, q::rest =>
    match known q with
    | none => q :: freshRequests h (known.learn q (h q)) rest
    | some _ => freshRequests h known rest

private theorem freshRequests_skip_known (h : Hash) (known : KnownAnswers)
    {pre tail : List Query} (found : ∀ q ∈ pre, known q = some (h q)) :
    freshRequests h known (pre ++ tail) = freshRequests h known tail := by
  induction pre with
  | nil => rfl
  | cons q rest ih =>
    rw [List.cons_append,freshRequests,found q List.mem_cons_self]
    exact ih (fun r hr => found r (List.mem_cons_of_mem _ hr))

theorem freshRequests_of_first {α : Type} {known : KnownAnswers} {h : Hash}
    {prog : OracleComp HashSpec α} {q : Query} (agree : known.Agrees h)
    (first : nextUnread known prog = some q) :
    freshRequests h known (Uniform2752.Asked.calls h prog) =
      q :: freshRequests h (known.learn q (h q)) (Uniform2752.Asked.calls h prog) := by
  have info := nextUnread_spec known h prog agree
  rw [first] at info
  obtain ⟨pre,tail,split,missing,found⟩ := info
  have all (r : Query) (mem : r ∈ pre) : (known.learn q (h q)) r = some (h r) := by
    by_cases eq : r = q
    · subst r
      simp [KnownAnswers.learn]
    · rw [KnownAnswers.learn,Function.update_of_ne eq]
      exact found r mem
  rw [split,freshRequests_skip_known h known found,freshRequests_skip_known h _ all]
  rw [freshRequests,missing,freshRequests,KnownAnswers.learn,Function.update_self]

theorem freshRequests_of_none {α : Type} {known : KnownAnswers} {h : Hash}
    {prog : OracleComp HashSpec α} (agree : known.Agrees h)
    (done : nextUnread known prog = none) :
    freshRequests h known (Uniform2752.Asked.calls h prog) = [] := by
  have found := nextUnread_spec known h prog agree
  rw [done] at found
  simpa only [List.append_nil,freshRequests] using
    freshRequests_skip_known h known (tail := []) found

theorem freshRequests_length_le (h : Hash) (known : KnownAnswers) (qs : List Query) :
    (freshRequests h known qs).length ≤ qs.length := by
  induction qs generalizing known with
  | nil => exact le_rfl
  | cons q rest ih =>
    cases found : known q with
    | none =>
      simpa only [freshRequests,found,List.length_cons] using
        Nat.succ_le_succ (ih (known.learn q (h q)))
    | some a =>
      simpa only [freshRequests,found,List.length_cons] using
        (ih known).trans (Nat.le_succ rest.length)

/-- Repeated causal replay emits at most `fuel` first occurrences. -/
def replayFresh {α : Type} (prog : OracleComp HashSpec α) (h : Hash) : ℕ → KnownAnswers → List Query
  | 0, _ => []
  | k+1, known =>
    match nextUnread known prog with
    | none => []
    | some q => q :: replayFresh prog h k (known.learn q (h q))

theorem replayFresh_eq_take {α : Type} (prog : OracleComp HashSpec α) (h : Hash) (fuel : ℕ)
    (known : KnownAnswers) (agree : known.Agrees h) :
    replayFresh prog h fuel known =
      (freshRequests h known (Uniform2752.Asked.calls h prog)).take fuel := by
  induction fuel generalizing known with
  | zero => simp only [replayFresh,List.take_zero]
  | succ k ih =>
    rw [replayFresh]
    cases unread : nextUnread known prog with
    | none =>
      have all := nextUnread_spec known h prog agree
      rw [unread] at all
      have empty := freshRequests_skip_known h known (tail := []) all
      rw [List.append_nil] at empty
      rw [empty] <;> rfl
    | some q =>
      rw [freshRequests_of_first agree unread,List.take_succ_cons]
      exact congrArg (List.cons q) (ih (known.learn q (h q)) (KnownAnswers.learn_agrees agree q))

#print axioms nextUnread_spec
#print axioms replayFresh_eq_take

end Alias29.U2752.LogCap.Price

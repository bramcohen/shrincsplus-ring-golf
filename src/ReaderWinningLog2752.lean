import ReaderPassingMachine2752

/-! Player induction invariants in ReaderWinningMachine2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.U2752 (size images2752)
open _root_.Alias29.U2752.Verifier.Reference (Decoded accepted_iff)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins coin)
open Uniform2752.Reader.Program (queryList queryList_cons queryList_bind queryList_pure)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
noncomputable section
variable {pg : Programs size} {sk : SecretKey} {h : Hash} {pk : PublicKey}
  {es ev : History size} {log : SigningLog size}

structure Tracks (pg : Programs size) (sk : SecretKey) (h : Hash)
    (es : History size) (log : SigningLog size) (ev : History size) : Prop where
  sound : ∀ t ∈ log, t.2 = evalWithAnswerFn h (pg .sign (sk,t.1))
  issues : ∀ m v, Event.issue m v ∈ es →
    (⟨m,v⟩ : LogEntry size) ∈ log ∨ Event.issue m v ∈ ev
  reads : ∀ q, Event.read q (h q) ∈ ev → Read h es q

theorem Tracks.ask {q : Query} (f : Tracks pg sk h es log (.read q (h q)::ev)) :
    Tracks pg sk h es log ev := by
  refine ⟨f.sound,?_,fun j hj => f.reads j (List.mem_cons_of_mem _ hj)⟩
  intro m v hv
  rcases f.issues m v hv with old|rest
  · exact .inl old
  · exact .inr ((List.mem_cons.mp rest).resolve_left (by intro eq; cases eq))

theorem Tracks.sign {m : Message} {v : Option (Signature size)}
    (f : Tracks pg sk h es log (.issue m v::ev))
    (ok : v = evalWithAnswerFn h (pg .sign (sk,m))) :
    Tracks pg sk h es (log ++ [⟨m,v⟩]) ev := by
  refine ⟨?_,?_,fun j hj => f.reads j (List.mem_cons_of_mem _ hj)⟩
  · intro t ht
    rcases List.mem_append.mp ht with old|new
    · exact f.sound t old
    · rw [List.mem_singleton.mp new]
      exact ok
  · intro m' v' hv
    rcases f.issues m' v' hv with old|rest
    · exact .inl (List.mem_append_left _ old)
    rcases List.mem_cons.mp rest with eq|tail
    · cases eq
      exact .inl (List.mem_append_right _ List.mem_cons_self)
    · exact .inr tail

theorem hash_events {A : Type} (h : Hash) (pg : Programs size) (sk : SecretKey)
    (f : A → Bool) (p : OracleComp HashSpec A) :
    (Raw.eval h pg sk (hashTree (fun x => Raw.done (f x)) p)).2.2 =
      (queryList h p).map (fun q => Event.read q (h q)) := by
  induction p using OracleComp.inductionOn with
  | pure => rfl
  | query_bind q k ih =>
    rw [queryList_cons,List.map_cons]
    exact congrArg (List.cons (Event.read q (h q))) (ih (h q))

theorem finish_events (h : Hash) (pg : Programs size) (sk : SecretKey)
    (pk : PublicKey) (v : Forgery size) (log : SigningLog size) :
    (Raw.eval h pg sk (finish pg pk (some v) log)).2.2 =
      (queryList h (pg .verify (v.message,pk,v.signature))).map
        (fun q => Event.read q (h q)) := by
  unfold finish
  rw [hash_events,checkForgery,queryList_bind,queryList_pure,List.append_nil]

#print axioms Tracks.ask
#print axioms Tracks.sign
#print axioms hash_events
#print axioms finish_events
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease

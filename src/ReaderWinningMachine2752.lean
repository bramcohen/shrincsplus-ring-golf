import ReaderWinningLog2752

/-! Extract a verifier replay and its actual signing log.
See ReaderWinningMachine2752. -/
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

def Won (pg : Programs size) (sk : SecretKey) (h : Hash) (pk : PublicKey)
    (es : History size) : Prop :=
  ∃ (m : Message) (d : Decoded h m) (log : SigningLog size),
    Machine pg sk h m pk d es (needs d pk) log

theorem won_finish {v : Forgery size}
    (same : ∀ x, pg .verify x = machinePrograms images2752 .verify x)
    (win : (Raw.eval h pg sk (finish pg pk (some v) log)).1 = true)
    (tr : Tracks pg sk h es log (Raw.eval h pg sk (finish pg pk (some v) log)).2.2) :
    Won pg sk h pk es := by
  rw [finish_events] at tr
  have ev := (hash_eval h pg sk (fun ok => Raw.done (decide log.WithinLifetime && ok))
    (checkForgery pg pk log v)).1
  dsimp only [finish] at win
  rw [ev] at win
  simp only [Raw.eval,checkForgery,evalWithAnswerFn_bind,evalWithAnswerFn_pure,
    Bool.and_eq_true,decide_eq_true_eq] at win
  have ok := win.2.1
  rw [same,machinePrograms,evalWithAnswerFn_map] at ok
  have pass : (evalWithAnswerFn h
      (images2752.run .verify (v.message,pk,v.signature))).output = some () := by
    cases e : (evalWithAnswerFn h
      (images2752.run .verify (v.message,pk,v.signature))).output with
    | none => rw [e] at ok; contradiction
    | some u => cases u; rfl
  obtain ⟨d,⟨enc,accepted⟩,_⟩ := accepted_iff.mp pass
  refine ⟨v.message,d,log,machine_of_replay (same _) accepted ?_ ?_ ?_ ?_⟩
  · rw [enc]
    exact win.2.2
  · intro value issue
    rcases tr.issues _ _ issue with old|later
    · exact old
    obtain ⟨q,_,eq⟩ := List.mem_map.mp later
    cases eq
  · exact fun value hv => tr.sound ⟨v.message,value⟩ hv
  · intro q read
    rw [enc,hash_events] at read
    exact tr.reads q read

theorem won_player (tp : Coins)
    (same : ∀ x, pg .verify x = machinePrograms images2752 .verify x)
    (p : OracleComp (Interface size) (Option (Forgery size))) (i : ℕ)
    (win : (Raw.eval h pg sk (playerTree tp (finish pg pk) p i log)).1 = true)
    (tr : Tracks pg sk h es log
      (Raw.eval h pg sk (playerTree tp (finish pg pk) p i log)).2.2) :
    Won pg sk h pk es := by
  induction p using OracleComp.inductionOn generalizing i log with
  | pure v =>
    cases v with
    | none => exact False.elim (Bool.false_ne_true win)
    | some v => exact won_finish (v := v) same win tr
  | query_bind q k ih =>
    simp only [playerTree,OracleComp.construct_query_bind] at ih win tr
    cases q with
    | inl q =>
      cases q with
      | inl n => exact ih (coin tp i n) (log := log) (i+1) win tr
      | inr j => exact ih (h j) (log := log) i win (Tracks.ask (q := j) tr)
    | inr m =>
      let v := evalWithAnswerFn h (pg .sign (sk,m))
      exact ih v (log := log ++ [⟨m,v⟩]) i win (Tracks.sign (m := m) (v := v) tr rfl)

theorem won_compile (tp : Coins) (adv : Adversary size)
    (same : ∀ x, pg .verify x = machinePrograms images2752 .verify x)
    (win : (Raw.eval h pg sk (compile pg adv tp pk)).1 = true)
    (issues : ∀ m v, Event.issue m v ∈ es →
      Event.issue m v ∈ (Raw.eval h pg sk (compile pg adv tp pk)).2.2)
    (reads : ∀ q, Event.read q (h q) ∈ (Raw.eval h pg sk (compile pg adv tp pk)).2.2 →
      Read h es q) : Won pg sk h pk es :=
  won_player (log := []) tp same (adv pk) 0 win
    ⟨by simp,fun m v hv => .inr (issues m v hv),reads⟩

#print axioms won_finish
#print axioms won_player
#print axioms won_compile
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease

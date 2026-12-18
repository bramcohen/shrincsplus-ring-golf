import Uniform2754TransportBottomDriverRaw
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins coin meter meter_bind meter_hash)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
variable {sz : Sizes} (pg : Programs sz) (h : Hash) (tp : Coins) (sk : SecretKey) {A B : Type}

def handle := QueryImpl.ofLift World (WriterT (SigningLog sz) (OracleComp World)) +
  signingOracle pg sk

def reply (u i : ℕ) (q : (Interface sz).Domain) :
    ((Interface sz).Range q × SigningLog sz) × ℕ × ℕ :=
  match q with
  | .inl (.inl n) => ((coin tp i n,[]),u,i+1)
  | .inl (.inr j) => ((h j,[]),u+1,i)
  | .inr m =>
    let a := pg .sign (sk,m)
    ((evalWithAnswerFn h a,[⟨m,evalWithAnswerFn h a⟩]),u+calls h a,i)

theorem reply_eq (u i : ℕ) (q : (Interface sz).Domain) :
    meter h tp ((handle pg sk q).run) u i = reply pg h tp sk u i q := by
  cases q with
  | inl q => cases q <;> rfl
  | inr m =>
    change meter h tp ((signingOracle pg sk m).run) u i = _
    rw [signingOracle_run,meter_bind,meter_hash]
    rfl

def replay : OracleComp (Interface sz) A → ℕ → ℕ → (A × SigningLog sz) × ℕ × ℕ :=
  OracleComp.construct (fun a u i => ((a,[]),u,i)) fun q _ next u i =>
    let r := reply pg h tp sk u i q
    let v := next r.1.1 r.2.1 r.2.2
    ((v.1.1,r.1.2 ++ v.1.2),v.2)

theorem replay_eq (p : OracleComp (Interface sz) A) (u i : ℕ) :
    meter h tp ((simulateQ (handle pg sk) p).run) u i = replay pg h tp sk p u i := by
  induction p using OracleComp.inductionOn generalizing u i with
  | pure => rfl
  | query_bind q k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,WriterT.run_bind,map_eq_pure_bind,
      meter_bind,reply_eq,ih]
    rfl

theorem player_eval (f : A → SigningLog sz → Raw sz B)
    (p : OracleComp (Interface sz) A) (u i : ℕ) (log : SigningLog sz) :
    let a := replay pg h tp sk p u i
    let b := Raw.eval h pg sk (playerTree tp f p i log)
    let t := Raw.eval h pg sk (f a.1.1 (log ++ a.1.2))
    b.1 = t.1 ∧ u + b.2.1 = a.2.1 + t.2.1 := by
  induction p using OracleComp.inductionOn generalizing u i log with
  | pure => simp [playerTree,replay]
  | query_bind q k ih =>
    simp only [replay,playerTree,OracleComp.construct_query_bind] at ih ⊢
    cases q with
    | inl q =>
      cases q with
      | inl n => simpa only [reply,List.nil_append] using ih (coin tp i n) u (i+1) log
      | inr j =>
        simp only [reply,Raw.eval,List.nil_append,← Nat.add_assoc]
        exact ih (h j) (u+1) i log
    | inr m =>
      simp only [reply,Raw.eval,← List.append_assoc,← Nat.add_assoc]
      exact ih (evalWithAnswerFn h (pg .sign (sk,m))) (u+calls h (pg .sign (sk,m))) i
        (log ++ [⟨m,evalWithAnswerFn h (pg .sign (sk,m))⟩])

#print axioms player_eval
end
end Uniform2754.Compiler

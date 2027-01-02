import Alias29ColumnHandler
namespace Uniform2754.Compiler
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins coin)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
abbrev Interface (sz : Sizes) : OracleSpec ((ℕ ⊕ Query) ⊕ Message) := World + SigningSpec sz
abbrev Signature (sz : Sizes) := Bytes sz.signature

/-- Coins are fixed before compiling. The raw tree retains every query and
its continuation, including verifier calls after the submission. -/
inductive Raw (sz : Sizes) (A : Type) where
  | done (a : A)
  | ask (q : Query) (next : BitVec 256 → Raw sz A)
  | sign (m : Message) (next : Option (Signature sz) → Raw sz A)

inductive Event (sz : Sizes) where
  | read (q : Query) (v : BitVec 256)
  | issue (m : Message) (v : Option (Signature sz))

variable {sz : Sizes} {A B : Type}

def hashTree (finish : A → Raw sz B) : OracleComp HashSpec A → Raw sz B :=
  OracleComp.construct finish fun q _ next => .ask q next

def playerTree (tp : Coins) (finish : A → SigningLog sz → Raw sz B) :
    OracleComp (Interface sz) A → ℕ → SigningLog sz → Raw sz B :=
  OracleComp.construct (fun a _ log => finish a log) fun q _ next i log =>
    match q,next with
    | .inl (.inl n),next => next (coin tp i n) (i+1) log
    | .inl (.inr q),next => .ask q (fun v => next v i log)
    | .inr m,next => .sign m (fun v => next v i (log ++ [⟨m,v⟩]))

def finish (pg : Programs sz) (pk : PublicKey) (result : Option (Forgery sz))
    (log : SigningLog sz) : Raw sz Bool :=
  match result with
  | none => .done false
  | some v => hashTree (fun ok => .done (decide log.WithinLifetime && ok))
      (checkForgery pg pk log v)

def compile (pg : Programs sz) (adv : Adversary sz) (tp : Coins) (pk : PublicKey) :=
  playerTree tp (finish pg pk) (adv pk) 0 []

def Raw.eval (h : Hash) (pg : Programs sz) (sk : SecretKey) :
    Raw sz A → A × ℕ × List (Event sz)
  | .done a => (a,0,[])
  | .ask q next =>
    let r := eval h pg sk (next (h q))
    (r.1,1+r.2.1,.read q (h q)::r.2.2)
  | .sign m next =>
    let p := pg .sign (sk,m)
    let v := evalWithAnswerFn h p
    let r := eval h pg sk (next v)
    (r.1,calls h p+r.2.1,.issue m v::r.2.2)

theorem hash_eval (h : Hash) (pg : Programs sz) (sk : SecretKey)
    (finish : A → Raw sz B) (a : OracleComp HashSpec A) :
    let r := Raw.eval h pg sk (hashTree finish a)
    let tail := Raw.eval h pg sk (finish (evalWithAnswerFn h a))
    r.1 = tail.1 ∧ r.2.1 = calls h a + tail.2.1 ∧
      r.2.2.length = calls h a + tail.2.2.length := by
  induction a using OracleComp.inductionOn with
  | pure => simp [hashTree]
  | query_bind q k ih =>
    have t := ih (h q)
    simp only [hashTree,OracleComp.construct_query_bind,Raw.eval,calls,evalWithAnswerFn_bind,
      List.length_cons] at t ⊢
    refine ⟨t.1,?_,?_⟩
    · rw [t.2.1,Nat.add_assoc]; rfl
    · rw [t.2.2,Nat.add_comm _ 1,Nat.add_assoc]; rfl
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins coin meter meter_bind meter_hash)
open scoped Classical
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
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins meter meter_bind meter_hash metered execute)
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
variable {sz : Sizes} (pg : Programs sz) (h : Hash) (tp : Coins) (sk : SecretKey)
    (adv : Adversary sz) (pk : PublicKey)

def resolve (z : Option (Forgery sz) × SigningLog sz) : OracleComp World Bool := do
  let some v := z.1 | return false
  let forged ← liftM (checkForgery pg pk z.2 v)
  return decide z.2.WithinLifetime && forged

def after : OracleComp World Bool := do
  let some key ← liftM (pg .keygen sk) | return false
  let z ← _root_.Alias29.Contest.interact pg sk adv key
  resolve pg key z

theorem finish_eq (z : Option (Forgery sz) × SigningLog sz) (u i : ℕ) :
    let r := Raw.eval h pg sk (finish pg pk z.1 z.2)
    meter h tp (resolve pg pk z) u i = (r.1,u+r.2.1,i) := by
  rcases z with ⟨_|v,log⟩
  · rfl
  have e := hash_eval h pg sk (fun ok => Raw.done (decide log.WithinLifetime && ok))
    (checkForgery pg pk log v)
  simp only [Raw.eval,Nat.add_zero] at e
  simp only [resolve,finish,meter_bind,meter_hash,e.1,e.2.1]
  rfl

theorem compile_eq (kg : evalWithAnswerFn h (pg .keygen sk) = some pk) :
    let r := Raw.eval h pg sk (compile pg adv tp pk)
    execute h tp (count (after pg sk adv) 0) 0 = (r.1,calls h (pg .keygen sk) + r.2.1) := by
  let u := calls h (pg .keygen sk)
  let z := replay pg h tp sk (adv pk) u 0
  have eq : meter h tp (_root_.Alias29.Contest.interact pg sk adv pk) u 0 = z :=
    replay_eq pg h tp sk (adv pk) u 0
  have e := player_eval pg h tp sk (finish pg pk) (adv pk) u 0 []
  simp only [List.nil_append] at e
  rw [metered]
  simp only [after,meter_bind,meter_hash,kg,Nat.zero_add]
  rw [eq,finish_eq]
  exact Prod.ext e.1.symm e.2.symm

theorem count_steps (low : ∀ m, 1 ≤ calls h (pg .sign (sk,m))) {A : Type} (t : Raw sz A) :
    (Raw.eval h pg sk t).2.2.length ≤ (Raw.eval h pg sk t).2.1 := by
  induction t with
  | done => simp [Raw.eval]
  | ask q next ih =>
    simp only [Raw.eval,List.length_cons]
    have := ih (h q)
    omega
  | sign m next ih =>
    simp only [Raw.eval,List.length_cons]
    have := ih (evalWithAnswerFn h (pg .sign (sk,m)))
    have := low m
    omega

theorem paid (kg : evalWithAnswerFn h (pg .keygen sk) = some pk)
    (floor : 3 ≤ calls h (pg .keygen sk))
    (low : ∀ m, 1 ≤ calls h (pg .sign (sk,m))) (Q : ℕ)
    (win : let r := execute h tp (count (after pg sk adv) 0) 0
           r.1 = true ∧ r.2 ≤ Q) :
    let r := Raw.eval h pg sk (compile pg adv tp pk)
    r.1 = true ∧ r.2.2.length ≤ Q-3 := by
  rw [compile_eq pg h tp sk adv pk kg] at win
  have len := count_steps pg h sk low (compile pg adv tp pk)
  exact ⟨win.1,by have := win.2; omega⟩
end
end Uniform2754.Compiler

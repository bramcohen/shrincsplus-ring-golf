import Alias29ColumnHandler
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins coin)
open scoped Classical
noncomputable section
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

#print axioms hash_eval
end
end Uniform2754.Compiler

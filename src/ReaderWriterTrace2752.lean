import ReaderWriterPad2752
import Uniform2754TransportBottomDriverUnderExact
import Uniform2754TransportBottomDriverTerminal

/-! Exact chronological trace and occurrence count. See R9aWriter2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
open ShrincsGolf OracleComp
open _root_.Alias29.Contest
open ReaderService (pad reads)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000
noncomputable section
variable {sz : Sizes} {D : Type} (pg : Programs sz) (sk : SecretKey) (h : Hash)

def issues : List (Event sz) → ℕ
  | [] => 0
  | .read _ _ :: es => issues es
  | .issue _ _ :: es => issues es + 1

def expand (B : ℕ) : List (Event sz) → List (Event sz)
  | [] => []
  | .read q a :: es => .read q a :: expand B es
  | .issue m z :: es =>
    List.replicate B (.read starQuery (h starQuery)) ++ .issue m z :: expand B es

theorem reads_eval (u : Raw sz Bool) (B : ℕ) :
    let r := Raw.eval h pg sk u
    Raw.eval h pg sk (reads starQuery u B) =
      (r.1,B+r.2.1,List.replicate B (.read starQuery (h starQuery)) ++ r.2.2) := by
  induction B with
  | zero => simp [reads]
  | succ B ih =>
    simp only [reads,Raw.eval,ih,List.replicate_succ,List.cons_append]
    rw [show 1 + (B + (Raw.eval h pg sk u).2.1) = B.succ + (Raw.eval h pg sk u).2.1 by omega]

theorem trace (u : Raw sz Bool) (B : ℕ) :
    let v := Raw.eval h pg sk u
    let w := Raw.eval h pg sk (pad starQuery B u)
    w.1 = v.1 ∧ w.2.2 = expand h B v.2.2 := by
  induction u with
  | done a => exact ⟨rfl,rfl⟩
  | ask q k ih =>
    obtain ⟨eq,events⟩ := ih (h q)
    simp only [pad,Raw.eval,expand,eq,events,and_self]
  | sign m k ih =>
    obtain ⟨eq,events⟩ := ih (evalWithAnswerFn h (pg .sign (sk,m)))
    simp only [pad,reads_eval,Raw.eval,expand]
    exact ⟨eq, congrArg (fun es : List (Event sz) => List.replicate B (Event.read starQuery (h starQuery)) ++
      Event.issue m (evalWithAnswerFn h (pg .sign (sk,m))) :: es) events⟩

theorem count_pad (u : Raw sz Bool) (B saved : ℕ)
    (low : ∀ m, B+1+saved ≤ calls h (pg .sign (sk,m))) :
    let v := Raw.eval h pg sk u
    (Raw.eval h pg sk (pad starQuery B u)).2.2.length + saved * issues v.2.2 ≤ v.2.1 := by
  induction u with
  | done a => simp [pad,Raw.eval,issues]
  | ask q k ih =>
    have bound := ih (h q)
    simp only [pad,Raw.eval,List.length_cons,issues]
    try dsimp only at bound
    omega
  | sign m k ih =>
    have bound := ih (evalWithAnswerFn h (pg .sign (sk,m)))
    have floor := low m
    simp only [pad,reads_eval,Raw.eval,List.length_append,List.length_replicate,
      List.length_cons,issues,Nat.mul_add,Nat.mul_one]
    try dsimp only at bound
    have combine : ∀ a b c d : ℕ, B+1+saved ≤ a → b+c ≤ d →
        B+(b+1)+(c+saved) ≤ a+d := by intros; omega
    exact combine _ _ _ _ floor bound

theorem walk_prefix (p : Service sz D) (u : Raw sz Bool) (es : History sz)
    (rel : D → Bool) (i : ℕ) :
    (Uniform2754.Compiler.walk pg sk h p ((u,es),rel) i).1.2 =
      ((Raw.eval h pg sk u).2.2.take i).reverse ++ es := by
  induction i generalizing u es rel with
  | zero => simp [Uniform2754.Compiler.walk]
  | succ i ih =>
    rw [Uniform2754.Compiler.walk]
    cases u with
    | done a =>
      simp only [Uniform2754.Compiler.follow,Uniform2754.Compiler.honest,ih,Raw.eval,List.take_nil]
    | ask q k | sign q k =>
      simp only [Uniform2754.Compiler.follow,Uniform2754.Compiler.honest,ih,Raw.eval,List.take_succ_cons,List.reverse_cons,
        List.append_assoc,List.singleton_append]

theorem real_prefix (p : Service sz D) (u : Raw sz Bool) (B i : ℕ) :
    (real pg sk h p (pad starQuery B u) i).1.2 =
      ((expand h B (Raw.eval h pg sk u).2.2).take i).reverse := by
  rw [real,walk_prefix,List.append_nil,(trace pg sk h u B).2]

#print axioms reads_eval
#print axioms trace
#print axioms count_pad
#print axioms walk_prefix
#print axioms real_prefix
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter

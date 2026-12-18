import Alias29ColumnInvoices
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 310000
set_option maxRecDepth 2900
set_option exponentiation.threshold 10000
variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
namespace Local
def OnPath : Session → Nat → S → Prop :=
  OracleComp.construct (fun _ _ _ => True) fun q _ next i s =>
    match q, next with
    | .inl (.inl n),next => next (coin w.coins i n) (i+1) s
    | .inl (.inr j),next =>
      match w.frame j with
      | some (x,m) =>
        let z := w.fiber s x m (T (x,m))
        z.1 = h j ∧ next (h j) i z.2
      | none =>
        let z := w.other s j
        z.1 = h j ∧ next (h j) i z.2
    | .inr m,next =>
        let z := w.signed s m (opening d r T m)
        z.1 = answerAt h sk m ∧ next (answerAt h sk m) i z.2

theorem afterDigest (j : Query) (x : Salt) (m : Message) (f : BitVec 256 → Session)
    (i : ℕ) (s : S) (q L : ℕ) (c : View) (ok : TInv d r T c)
    (fr : w.frame j = some (x,m)) (rel : (w.fiber s x m (T (x,m))).1 = h j) :
    during w d r T (FSpec.query (.inl (.inr j)) >>= f) i s (q+1) L c =
      during w d r T (f (h j)) i (w.fiber s x m (T (x,m))).2 q L (askHash d r T x m c) := by
  unfold during
  simp only [compile,OracleComp.construct_query_bind,fr,Trace.digest,erun]
  rw [(askHash_ok d r T x m c ok).1,rel]
  rfl

theorem afterOutside (j : Query) (f : BitVec 256 → Session)
    (i : ℕ) (s : S) (q L : ℕ) (c : View)
    (fr : w.frame j = none) (rel : (w.other s j).1 = h j) :
    during w d r T (FSpec.query (.inl (.inr j)) >>= f) i s (q+1) L c =
      during w d r T (f (h j)) i (w.other s j).2 q L c := by
  unfold during
  simp only [compile,OracleComp.construct_query_bind,fr,Trace.other,erun]
  rw [rel]

theorem afterSign (m : Message) (f : Option Sig → Session)
    (i : ℕ) (s : S) (q L : ℕ) (c : View) (ok : TInv d r T c) (rel : (w.signed s m (opening d r T m)).1 = answerAt h sk m) :
    during w d r T (FSpec.query (.inr m) >>= f) i s (q+1) (L+1) c =
      during w d r T (f (answerAt h sk m)) i (w.signed s m (opening d r T m)).2 q L
        (askSign d r T m c) := by
  unfold during
  simp only [compile,OracleComp.construct_query_bind,Trace.sign,erun]
  rw [(askSign_ok d r T m c ok).1,rel]
  rfl
#print axioms afterSign
#print axioms afterDigest
end Local
end
end Short2755.Primary.RootGame.Alias29.External.Projection

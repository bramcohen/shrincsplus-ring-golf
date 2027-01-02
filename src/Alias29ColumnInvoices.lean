import Alias29ColumnEscort
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 310000
set_option maxRecDepth 2900
section
section
variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
abbrev Session := OracleComp FSpec (Option Submit)
def during (p : Session) (i : ℕ) (s : S) (q L : ℕ) (c : View) :=
  (erun d r T (compile w (finish w) p i s).player q L c).1

theorem afterDigest (j : Query) (x : Salt) (m : Message) (f : BitVec 256 → Session)
    (i : ℕ) (s : S) (q L : ℕ) (c : View) (ok : TInv d r T c)
    (fr : w.frame j = some (x,m)) (rel : Mirrors w h sk d r T) :
    during w d r T (FSpec.query (.inl (.inr j)) >>= f) i s (q+1) L c =
      during w d r T (f (h j)) i (w.fiber s x m (T (x,m))).2 q L (askHash d r T x m c) := by
  unfold during
  simp only [compile,OracleComp.construct_query_bind,fr,Trace.digest,erun]
  rw [(askHash_ok d r T x m c ok).1,rel.framed _ _ _ _ fr]
  rfl

theorem afterOutside (j : Query) (f : BitVec 256 → Session)
    (i : ℕ) (s : S) (q L : ℕ) (c : View)
    (fr : w.frame j = none) (rel : Mirrors w h sk d r T) :
    during w d r T (FSpec.query (.inl (.inr j)) >>= f) i s (q+1) L c =
      during w d r T (f (h j)) i (w.other s j).2 q L c := by
  unfold during
  simp only [compile,OracleComp.construct_query_bind,fr,Trace.other,erun]
  rw [rel.outside _ _ fr]

theorem afterSign (m : Message) (f : Option Sig → Session)
    (i : ℕ) (s : S) (q L : ℕ) (c : View) (ok : TInv d r T c) (rel : Mirrors w h sk d r T) :
    during w d r T (FSpec.query (.inr m) >>= f) i s (q+1) (L+1) c =
      during w d r T (f (answerAt h sk m)) i (w.signed s m (opening d r T m)).2 q L
        (askSign d r T m c) := by
  unfold during
  simp only [compile,OracleComp.construct_query_bind,Trace.sign,erun]
  rw [(askSign_ok d r T m c ok).1,rel.signed]
  rfl
#print axioms afterSign
#print axioms afterDigest
end

variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
variable (tp : Coins) (u i : ℕ)
def paste (L : Log) (z : (Option Submit × Log) × ℕ × ℕ) :=
  ((z.1.1, L ++ z.1.2), z.2)

theorem sc_query (j : FSpec.Domain) (f : FSpec.Range j → Session) :
    scripted h tp sk (FSpec.query j >>= f) u i =
      let z := respond h tp sk u i j
      paste z.1.2 (scripted h tp sk (f z.1.1) z.2.1 z.2.2) := by
  unfold scripted paste
  rw [OracleComp.construct_query_bind]

theorem paste_nil (z : (Option Submit × Log) × ℕ × ℕ) : paste [] z = z := by
  simp only [paste, List.nil_append,Prod.mk.eta]

def put (m : Message) := paste [⟨m,answerAt h sk m⟩]
attribute [local irreducible] scripted paste
theorem sc_coin (n : ℕ) (f : Fin (n+1) → Session) :
    scripted h tp sk (FSpec.query (.inl (.inl n)) >>= f) u i =
      scripted h tp sk (f (coin tp i n)) u (i+1) := by
  rw [sc_query];simp only [respond,paste_nil,put]
theorem sc_hash (j : Query) (f : BitVec 256 → Session) :
    scripted h tp sk (FSpec.query (.inl (.inr j)) >>= f) u i =
      scripted h tp sk (f (h j)) (u+1) i := by
  rw [sc_query];simp only [respond,paste_nil,put]
theorem sc_sign (m : Message) (f : Option Sig → Session) :
    scripted h tp sk (FSpec.query (.inr m) >>= f) u i =
      put h sk m (scripted h tp sk (f (answerAt h sk m)) (u+usedAt h sk m) i) := by
  rw [sc_query];simp only [respond,paste_nil,put]
#print axioms sc_sign
end

variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
variable (tp : Coins) (u i : ℕ)
theorem length_le (min : ∀ m, 1 ≤ usedAt h sk m) (p : Session) :
    u + (scripted h tp sk p u i).1.2.length ≤ (scripted h tp sk p u i).2.1 := by
  induction p using OracleComp.inductionOn generalizing u i with
  | pure => simp only [scripted,OracleComp.construct_pure,List.length_nil,Nat.add_zero,le_refl]
  | query_bind q f ih =>
    rcases q with (n|j)|m
    · rw [sc_coin]
      exact ih _ _ _
    · rw [sc_hash]
      exact (Nat.add_le_add_right (Nat.le_succ u) _).trans (ih _ _ _)
    · rw [sc_sign]
      simp only [put,paste,List.singleton_append,List.length_cons]
      have z := ih (answerAt h sk m) (u+usedAt h sk m) i
      have f := min m
      omega
#print axioms length_le
end
end Short2755.Primary.RootGame.Alias29.External.Projection

import Alias29ColumnTrace
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images ShrincsGolf
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
abbrev FSpec : OracleSpec ((ℕ ⊕ Query) ⊕ Message) := World + SigningSpec candidate.sizes
abbrev Sig := Bytes candidate.sizes.signature
abbrev Submit := Forgery candidate.sizes
abbrev Coins := ℕ × ℕ → ℕ
def coin (tp : Coins) (i n : ℕ) : Fin (n+1) :=
  ⟨tp (i,n) % (n+1),Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Deterministic callbacks after fixing the private coins and all non-digest
randomness. The remaining draws come from the digest game. -/
structure Env (S : Type) where
  coins : Coins
  frame : Query → Option (Salt × Message)
  fiber : S → Salt → Message → Option Answer → BitVec 256 × S
  other : S → Query → BitVec 256 × S
  signed : S → Message → Option (Salt × Answer) → Option Sig × S
  salt : Sig → Salt

variable {S E α : Type} (w : Env S)
def compile (finish : α → S → Trace E) : OracleComp FSpec α → Nat → S → Trace E :=
  OracleComp.construct (fun a _ s => finish a s) fun q _ next i s =>
    match q,next with
    | .inl (.inl n),next => next (coin w.coins i n) (i+1) s
    | .inl (.inr q),next =>
      match w.frame q with
      | some (r,m) => Trace.digest r m fun o =>
        let z := w.fiber s r m o
        next z.1 i z.2
      | none =>
        let z := w.other s q
        Trace.other (next z.1 i z.2)
    | .inr m,next => Trace.sign m fun o =>
        let z := w.signed s m o
        next z.1 i z.2

abbrev Terminal (S : Type) := S × Option (Submit × Option Answer)
def finish (f : Option Submit) (s : S) : Trace (Terminal S) :=
  match f with
  | none => Trace.done (s,none)
  | some v => Trace.digest (w.salt v.signature) v.message fun o => Trace.done (s,some (v,o))

def opponent (a : Player) (pk : PublicKey) (s : S) :=
  compile w (finish w) (a pk) 0 s

theorem run_forger (a : Player) (pk : PublicKey) (s : S) (d : Dig) (q n : Nat) (b e : List Answer) :
    Prod.snd <$> (opponent w a pk s).play d q n (initSt b e) =
      run d (opponent w a pk s).player q n (initSt b e) :=
  (opponent w a pk s).forget _ _ _ _
#print axioms run_forger
end
end Short2755.Primary.RootGame.Alias29.External.Projection

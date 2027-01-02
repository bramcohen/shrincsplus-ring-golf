import Alias29ColumnSecurity
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images ShrincsGolf
open scoped ENNReal Classical
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 1050000
set_option maxRecDepth 8000
section
abbrev State := St Salt Message Answer
abbrev Dig := Prm Salt Answer
abbrev Move := Adv Salt Message Answer
structure Trace (E : Type) where
  player : Move
  play : Dig → ℕ → ℕ → State → ProbComp (Option E × State)
  forget : ∀ d q n s, Prod.snd <$> play d q n s = run d player q n s

namespace Trace
variable {E : Type}
def done (e : E) : Trace E where
  player := .done
  play _ _ _ s := pure (some e,s)
  forget d q n s := by simp [run]

def digest (r : Salt) (m : Message) (f : Option Answer → Trace E) : Trace E where
  player := .hq r m (fun a => (f a).player)
  play d q n s := match q with
    | 0 => pure (none,s)
    | k+1 => hqStep d r m s >>= fun a => (f a.1).play d k n a.2
  forget d q n s := by
    cases q with
    | zero => simp [run]
    | succ k =>
      simp only [run,map_bind]
      exact bind_congr fun a => (f a.1).forget _ _ _ _

def sign (m : Message) (f : Option (Salt × Answer) → Trace E) : Trace E where
  player := .sign m (fun a => (f a).player)
  play d q n s := match q,n with
    | k+1,j+1 => signStep d m s >>= fun a => (f a.1).play d k j a.2
    | _,_ => pure (none,s)
  forget d q n s := by
    cases q <;> cases n <;> simp only [run,map_bind,map_pure,Prod.snd]
    exact bind_congr fun a => (f a.1).forget _ _ _ _

def other (f : Trace E) : Trace E where
  player := .other f.player
  play d q n s := match q with
    | 0 => pure (none,s)
    | k+1 => otherStep d s >>= fun t => f.play d k n t
  forget d q n s := by
    cases q with
    | zero => simp [run]
    | succ k =>
      simp only [run,map_bind]
      exact bind_congr fun _ => f.forget _ _ _ _

theorem upper (t : Trace E) (d : Dig) (q n : Nat) (s : State)
    (F : Option E × State → ℝ≥0∞) (G : State → ℝ≥0∞)
    (e : ∀ x ∈ support (t.play d q n s), F x ≤ G x.2) :
    expectedValue (t.play d q n s) F ≤ expectedValue (run d t.player q n s) G := by
  rw [←t.forget,expectedValue_map]
  exact expectedValue_mono_of_support e
#print axioms upper
end Trace
end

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

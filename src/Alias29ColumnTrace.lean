import Alias29ColumnSecurity
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images ShrincsGolf
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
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
end Short2755.Primary.RootGame.Alias29.External.Projection

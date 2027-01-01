import Uniform2752NonceTarget

/-! The finite off-place table is a concrete isolated observation. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
open Channel _root_.Alias29.TableRun Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary Windows RateAudit Counter92 Channel.Live
open Uniform2754.Calls.Wire (Ring)
variable {p : P} {loc : Query → P} {u : ℕ}
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
variable {Ω C : Type} {N : ℕ} {D : Finset Query}
    {B : Draw Ω K V N D} {ω : {o // B.usable o}} {i j : Half}
    {v : Trial K} {a : VisitWitness v D C p}
open Uniform2752.KeyTreeSep (QAll qall_pure qall_query qall_map)

def readOff (p : P) : List Query → OracleComp HashSpec Hash
  | [] => pure (fun _ => 0)
  | q :: qs =>
    if Away p q then
      (HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= fun word =>
        (fun h x => if x = q then word else h x) <$> readOff p qs
    else readOff p qs

theorem readOffAway (p : P) (qs : List Query) : QAll (Away p) (readOff p qs) := by
  induction qs with
  | nil => exact qall_pure _ _
  | cons q qs ih =>
    rw [readOff]
    split
    next away => exact qall_query _ _ _ away fun _ => qall_map _ _ _ ih
    next => exact ih

theorem readOffEq (p : P) (qs : List Query) (h : Hash) (x : Query) :
    evalWithAnswerFn h (readOff p qs) x = if x ∈ qs ∧ Away p x then h x else 0 := by
  induction qs with
  | nil => simp [readOff]
  | cons q qs ih =>
    rw [readOff]
    by_cases ok : Away p q
    · have ask : evalWithAnswerFn h (HashSpec.query q : OracleComp HashSpec (BitVec 256)) = h q := rfl
      rw [if_pos ok,evalWithAnswerFn_bind,ask,evalWithAnswerFn_map]
      by_cases eq : x = q
      · subst x; simp [ok]
      · simp [eq,ih]
    · rw [if_neg ok,ih]
      by_cases eq : x = q
      · subst x; simp [ok]
      · simp [eq]

def snapshot (p : P) (D : Finset Query) (h : Hash) : Hash :=
  fun q => if q ∈ D ∧ Away p q then h q else 0

def readTest (p : P) (D : Finset Query) (test : ℕ → Hash → Prop) : Observation p :=
  ⟨Hash,readOff p D.toList,readOffAway p D.toList,test⟩

theorem readTestSeen (p : P) (D : Finset Query) (test : ℕ → Hash → Prop) (h : Hash) (i : ℕ) :
    (readTest p D test).seen h i ↔ test i (snapshot p D h) := by
  have eq : evalWithAnswerFn h (readOff p D.toList) = snapshot p D h := by
    funext q
    rw [readOffEq]
    simp only [snapshot,Finset.mem_toList]
  change test i (evalWithAnswerFn h (readOff p D.toList)) ↔ _
  rw [eq]

#print axioms readOffAway
#print axioms readOffEq
#print axioms readTestSeen
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce

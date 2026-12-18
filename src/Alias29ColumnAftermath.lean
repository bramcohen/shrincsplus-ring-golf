import Alias29ColumnPlayed
import Alias29ColumnReply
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
variable (rel : Mirrors w h sk d r T) (min : ∀ m, 1 ≤ usedAt h sk m)
open Experiment
variable (a : Player) (Q L : ℕ) (s : S) (pk : PublicKey)
def verifies (v : Submit) :=
  (evalWithAnswerFn h (machinePrograms candidate .verify (v.message,pk,v.signature))).isSome = true

def ExceptionAt (covered : List Answer → Answer → Prop) (b : View) (v : Submit) :=
  T (w.salt v.signature,v.message) = none ∨
    (∃ x, T (w.salt v.signature,v.message) = some x ∧ ¬covered b.sd x) ∨
    (IsSignedAt b v.message (w.salt v.signature) ∧
      chosen d r T v.message = some (w.salt v.signature) ∧
      answerAt h sk v.message ≠ some v.signature)
theorem empty_unsigned (m : Message) (x : Salt) :
    ¬ IsSignedAt (emptyCore : View) m x := by
  rintro ⟨g,e|⟨k,e⟩⟩ <;> cases e
theorem from_honest (b : View) (m : Message) (x : Salt) (y : Answer)
    (e : isHonestSig b x m y) : IsSignedAt b m x := by
  obtain ⟨k,h|h⟩ := e
  · exact ⟨y,Or.inr ⟨k,h⟩⟩
  exact ⟨y,Or.inl h⟩

theorem disjoin (g : Game Answer) (b : View) (win : Reached w h sk d r T pk b) :
    Stopped.signal g b ∨ ∃ v, verifies h pk v ∧ ExceptionAt w h sk d r T g.covered b v := by
  obtain ⟨v,log,novel,ok,hv⟩ := win
  by_cases e : IsSignedAt b v.message (w.salt v.signature)
  · obtain ⟨o,k⟩ := (hv.tracked _ _ e).resolve_left (empty_unsigned _ _)
    exact Or.inr ⟨v,ok,Or.inr (Or.inr ⟨e,k,fun eq => novel ⟨_,o,rfl,eq⟩⟩)⟩
  cases ht : T (w.salt v.signature,v.message) with
  | none => exact Or.inr ⟨v,ok,Or.inl ht⟩
  | some y =>
    by_cases good : g.covered b.sd y
    · exact Or.inl ⟨_,(hv.visible y ht).resolve_right e,fun k => e (from_honest b _ _ _ k),good⟩
    exact Or.inr ⟨v,ok,Or.inr (Or.inl ⟨y,ht,good⟩)⟩

attribute [local irreducible] frame mergeH opening answerAt
theorem realMirrors (G : Hash) (fib : FibTab) (tp : Coins)
    (sign : S → Message → Option (Salt × Answer) → Option Sig × S)
    (law : ∀ z m, (sign z m (opening d r T m)).1 = answerAt (mergeH G fib T) sk m) :
    Mirrors (physicalEnv G fib tp sign) (mergeH G fib T) sk d r T where
  framed _ j _ _ e := (rawReply G fib T j e).symm
  outside _ j e := (otherReply G fib T j e).symm
  signed := law
#print axioms disjoin
#print axioms realMirrors
end
end Short2755.Primary.RootGame.Alias29.External.Projection

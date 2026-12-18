import Uniform2754ImagesKeptLoop
import Uniform2754ImagesSearchTotal
namespace Alias29.U2754.Images.Kept
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.U2754.Images.Format (Sig)
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
set_option exponentiation.threshold 24000

open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (secretAt msg start)
noncomputable section
attribute [local irreducible] secretAt msg

open Uniform2754.Calls
open Uniform2754.Calls.Hypertree (State)
open Alias29.U2754.Digest (Answer Place)
open Uniform2754.Calls.Digest (Stage Mark pick blocked)
open scoped Classical
attribute [local irreducible] Bank.book
set_option synthInstance.maxSize 35000

structure Live (M : Type) where
  tag : Mark
  journal : State Unit
  mem : M

abbrev Result (M : Type) := Sig ⊕ (Stage × M)
structure Body (M : Type) where
  key : SecretKey → Effect (Option PublicKey)
  prepare : SecretKey → Effect (Option (Live M))
  attempt : SecretKey → Live M → Answer → Place → Effect (Result M)
  check : Message → PublicKey → Sig → RawDigest → Effect Bool

variable {M : Type} (z : Body M) (sk : SecretKey)
def advance (s : Live M) (j : ℕ) (p : Place) (d : Stage × M) : Live M :=
  ⟨s.tag,s.journal.record j p d.1 (),d.2⟩
def decideNext (s : Live M) (j : ℕ) (p : Place) : Result M → Decision (Live M)
  | .inl b => .issue b
  | .inr d => .retry (advance s j p d)
def enter (_ : Message) (s : Live M) (k : ℕ) (_ : Salt) (x : RawDigest) : Effect (Decision (Live M)) :=
  match pick s.tag x.toFin with
  | none => pure .skip
  | some p =>
    if blocked (s.journal.past (25-k)) p then pure .skip
    else do
      let y ← z.attempt sk s x.toFin p
      pure (decideNext s (25-k) p y)
def engine : Code (Live M) := ⟨z.key,z.prepare,enter z,z.check⟩

variable (h : Hash) (seed : BitVec 128) (e : Bank.Context) (u : Bank.Setup) (c : Bank.Context)
    (f : Fixed.Forest)
structure Sim where
  valid : ℕ → Live M → Prop
  mark : ∀ j s, valid j s → s.tag = u.mark
  attempt : ∀ j s a p, valid j s → j < 26 → pick u.mark a = some p →
      ¬ blocked (s.journal.past j) p →
    let b := z.attempt sk s a p
    let v := Bank.searchAttempt seed e u a p (Bank.rawSearch c) (Fixed.path p f)
    calls h b ≤ v.calls ∧
    match evalWithAnswerFn h b with
    | .inl _ => v.retry = none
    | .inr d => v.retry = some d.1 ∧ valid (j+1) (advance s j p d)
#print axioms engine

end
end Alias29.U2754.Images.Kept


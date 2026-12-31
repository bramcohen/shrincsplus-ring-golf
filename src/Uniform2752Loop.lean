import Uniform2754FailureStage
import Alias29MessageWords
import HonestSaltWire
import HonestRetryBound
namespace Uniform2752.Loop
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Uniform2754.Calls.Digest (Stage)
open Alias29.SignRetry (Decision Visit exhausted)
open Alias29.Contest.SaltWire (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
noncomputable section
set_option autoImplicit false
attribute [local irreducible] msg
variable {Pl Out : Type}
abbrev History (Pl : Type) := List (Pl × Stage)
structure Job (Pl Out : Type) where
 select : History Pl → BitVec 256 → Option Pl
 visit : Salt → BitVec 256 → Pl → OracleComp HashSpec (Stage ⊕ Out)
def nonce (base : Salt) (top n : ℕ) : Salt := base + ((top - 1 - n : ℕ) : Salt)
variable (J : Job Pl Out) (m : Message) (base : Salt) (top slots : ℕ)
def step (h : Hash) (n : ℕ) (fs : History Pl) : Decision (History Pl) :=
 match J.select fs (h (msg (nonce base top n) m)) with
 | none => .skip fs
 | some s =>
   match evalWithAnswerFn h (J.visit (nonce base top n) (h (msg (nonce base top n) m)) s) with
   | .inl stage => .retry (⟨s, stage⟩ :: fs)
   | .inr _ => .issue
def visitAt (h : Hash) : Visit (History Pl) Unit := fun n _ fs _ => step J m base top h n fs
end
end Uniform2752.Loop

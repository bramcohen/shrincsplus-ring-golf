import Uniform2752GiveUpRates
namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream msg
section
variable {Out : Type} (s : MachineState) (m : Message) {D : Finset Query}
 (mark : Digest.Mark)
 (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
def lockedOf (foot : Digest.Place → Set D) (fs : History Digest.Place) : Set D :=
 {d | d.val = seed s} ∪ {d | ∃ f ∈ fs, d ∈ foot f.1}
structure Reach where
 foot : Digest.Place → Set D
 outside : ∀ (salt : Salt) (a : BitVec 256) (p : Digest.Place) (q : Query),
  q ∈ footprint (liftM (visit salt a p) : OracleComp World (Stage ⊕ Out)) →
  q ∉ Set.range (message s) → ∀ hq : q ∈ D, (⟨q, hq⟩ : D) ∈ foot p
 family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h
 fresh_visit : ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
  fs.length + (k+1) = 26 → n + 1 ≤ 2^25 → ∀ a p, Digest.select mark fs a = some p →
  ¬ Digest.used fs p →
    ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
      retried (Refresh.frame (job mark visit) s n fs (lockedOf s foot fs) x (a, w)) = 1 →
       v.fails w
variable {s m mark visit}
variable (R : Reach (D := D) s mark visit) (loaded : Loaded s m)
end
end
end Uniform2752.GiveUp

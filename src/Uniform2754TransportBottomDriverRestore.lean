import Uniform2754TransportBottomDriverCapped
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection
    (Trace Dig DigTab Starts frame opening askHash askSign askHash_ok askSign_ok)
open _root_.Alias29.TableRun
open _root_.Alias29.Digest (Answer)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 1200
set_option exponentiation.threshold 10000
attribute [local irreducible] frame Channel.digestAt Channel.signedAt
namespace Channel
variable {sz : Sizes} {D : Type} (c : Channel sz D)
    (d : Dig) (r : Starts) (T : DigTab)
variable (x : D → Label)

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false
abbrev Check := Script → ℕ → Prop
def checkStep (b : CoreState) (prev : Check) (p : Script) (L : ℕ) : Prop :=
  match p with
  | .done => True
  | .other k => prev k L
  | .hq z m k => digestAt b z m = T (z,m) ∧ prev (k (T (z,m))) L
  | .sign m k => match L with
    | 0 => True
    | l+1 => signedAt b m = opening d r T m ∧ prev (k (opening d r T m)) l
def check (f : CoreState) : ℕ → Check :=
  Nat.rec (motive := fun _ => Check) (fun _ _ => True) (fun _ => checkStep d r T f)
theorem check_succ (f : CoreState) (n : ℕ) :
    check d r T f (n+1) = checkStep d r T f (check d r T f n) := rfl
theorem checked (p : Script) (n L : ℕ) (b : CoreState) (ok : TInv d r T b) :
    check d r T (erun d r T p n L b).1 n p L := by
  induction n generalizing L p b with
  | zero => trivial
  | succ n ih =>
    rw [check_succ]
    cases p with
    | done => trivial
    | other k => exact ih _ _ _ ok
    | hq z m k =>
      rw [erun,(askHash_ok d r T z m b ok).1]
      have h := (hash_later z m ok).valid
      exact ⟨digest_reply z m ok (later (k (T (z,m))) n L h),ih _ _ _ h⟩
    | sign m k =>
      cases L with
      | zero => trivial
      | succ L =>
        rw [erun,(askSign_ok d r T m b ok).1]
        have h := (sign_later m ok).valid
        exact ⟨sign_reply m ok (later (k (opening d r T m)) n L h),ih _ _ _ h⟩
#print axioms checked
end Channel
end
end Uniform2754.Compiler

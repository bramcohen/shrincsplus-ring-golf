import Uniform2754TransportBottomDriverRecovered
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
theorem all_replies (p : Script) (n L : ℕ) (b : CoreState) (ok : TInv d r T b) :
    let f := (erun d r T p n L b).1; conforms (fun z => digestAt f z.1 z.2) T (signedAt f) (opening d r T) n p L := by
  dsimp only
  induction n generalizing L p b with
  | zero => trivial
  | succ n ih =>
    rw [conforms_succ]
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
theorem replay_prefix (n L : ℕ) (t : Raw sz Bool) (es : History sz)
    (rel : D → Bool) (b : CoreState) (ok : TInv d r T b) :
    let f := c.ending d r T x t es rel n L b
    c.prefixOf x frame (fun z => digestAt f z.1 z.2) (signedAt f) n t es rel L =
      c.prefixOf x frame T (opening d r T) n t es rel L := by
  let f := c.ending d r T x t es rel n L b
  exact c.cap_agree x frame (fun z => digestAt f z.1 z.2) T (signedAt f) (opening d r T)
    n L t es rel (all_replies d r T (c.proj x frame t es rel).player n L b ok)

#print axioms replay_prefix
end Channel
end
end Uniform2754.Compiler

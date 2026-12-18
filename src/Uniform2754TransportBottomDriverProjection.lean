import Uniform2754TransportBottomDriverBranches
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
set_option maxRecDepth 3500
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
namespace Channel
variable {sz : Sizes} {D : Type} (c : Channel sz D)
    (d : Dig) (r : Starts) (T : DigTab)
variable (x : D → Label)
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false in
theorem projects (n L : ℕ) (t : Raw sz Bool) (es : History sz) (rel : D → Bool)
    (b : CoreState) (ok : TInv d r T b) :
    erun d r T (c.project x t es rel).player n L b =
      c.track d r T x n L ((t,es),rel) b := by
  induction n generalizing t es rel L b with
  | zero =>
    cases t with
    | done => rfl
    | sign => cases L <;> rfl
    | ask q k =>
      rewrite [ask_project]
      cases e : frame q with
      | some z => rcases z with ⟨z,m⟩; rfl
      | none => rfl
  | succ n ih =>
    cases t with
    | done => rfl
    | sign m k =>
      cases L with
      | zero => rfl
      | succ L =>
        rewrite [sign_project,sign_branch,track_step]
        change _ = c.tickSign d r T x m (c.track d r T x n) (L+1) k es rel b
        simp only [erun,tickSign]
        rw [(askSign_ok d r T m b ok).1]
        exact ih _ _ _ _ _ (askSign_ok d r T m b ok).2.1
    | ask q k =>
      rewrite [ask_project,track_step]
      change _ = c.tickAsk d r T x q (frame q) (c.track d r T x n) L k es rel b
      cases e : frame q with
      | some z =>
        rcases z with ⟨z,m⟩
        simp only [frame_branch,erun,tickAsk]
        rw [(askHash_ok d r T z m b ok).1]
        exact ih _ _ _ _ _ (askHash_ok d r T z m b ok).2.1
      | none =>
        simp only [ordinary_branch,erun,tickAsk]
        rw [ih _ _ _ _ _ ok]

#print axioms projects
end Channel
end
end Uniform2754.Compiler

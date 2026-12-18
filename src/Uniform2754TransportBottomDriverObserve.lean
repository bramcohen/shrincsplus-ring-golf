import Uniform2754TransportBottomDriverCapped
import Uniform2754TransportBottomDriverLimitedSafe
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
variable (p : Service sz D)
def observe : RunState sz D → Option (RunState sz D)
  | ((.done _,_),_) => none
  | z => some z
def advance (z : RunState sz D) := (p.machine (.done false)).step x z
theorem observed (t : Raw sz Bool) (es : History sz) (rel : D → Bool)
    (L : ℕ) (safe : t.Safe L) (n i : ℕ) (lt : i < n) :
    (cap x p t es rel n L)[i]? =
      observe ((advance x p)^[i] ((t,es),rel)) := by
  induction n generalizing t es rel L i with
  | zero => omega
  | succ n ih =>
    have done (b : Bool) : advance x p ((.done b,es),rel) = ((.done b,es),rel) := by
      have hm : (p.machine (.done false)).merge ((.done b,es),rel) = rel := by
        funext j
        change (rel j || false) = rel j
        simp
      unfold advance PublicRun.step
      rw [hm]
      rfl
    cases t with
    | done b =>
      rw [Function.iterate_fixed (done b)]
      exact List.getElem?_nil
    | ask q k =>
      cases i with
      | zero => rfl
      | succ i =>
        let a := (cached q es).getD (p.answer es q (PublicRun.visible x rel))
        have h : advance x p ((.ask q k,es),rel) = ((k a,.read q a :: es),rel) := by
          have hm : (p.machine (.done false)).merge ((.ask q k,es),rel) = rel := by
            funext j
            change (rel j || false) = rel j
            simp
          unfold advance PublicRun.step
          rw [hm]
          rfl
        rw [Function.iterate_succ_apply,h]
        exact ih _ _ _ L (safe a) i (by omega)
    | sign m k =>
      cases L with
      | zero => exact False.elim safe
      | succ L =>
        cases i with
        | zero => rfl
        | succ i =>
          let y := fun j => rel j || p.grant es m j
          let a := p.sign es m (PublicRun.visible x y)
          rw [Function.iterate_succ_apply]
          exact ih (k a) (.issue m a :: es) y L (safe a) i (by omega)
#print axioms observed
end Channel
end
end Uniform2754.Compiler

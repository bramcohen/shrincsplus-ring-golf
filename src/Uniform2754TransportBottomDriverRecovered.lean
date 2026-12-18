import Uniform2754TransportBottomDriverMatched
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
set_option maxHeartbeats 300000
set_option maxRecDepth 1200
set_option exponentiation.threshold 10000
attribute [local irreducible] frame Channel.digestAt Channel.signedAt
namespace Channel
variable {sz : Sizes} {D : Type} (c : Channel sz D)
    (d : Dig) (r : Starts) (T : DigTab)
variable (x : D → Label)

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false
variable (decode : Query → Option (Salt × Message))
variable (h1 h2 : DigTab) (s1 s2 : Message → Option (Salt × Answer))
def conformsStep (prev : Check) (p : Script) (L : ℕ) : Prop :=
  match p with
  | .done => True
  | .other k => prev k L
  | .hq z m k => h1 (z,m) = h2 (z,m) ∧ prev (k (h2 (z,m))) L
  | .sign m k => match L with
    | 0 => True
    | l+1 => s1 m = s2 m ∧ prev (k (s2 m)) l
def conforms : ℕ → Check :=
  Nat.rec (motive := fun _ => Check) (fun _ _ => True) (fun _ => conformsStep h1 h2 s1 s2)
theorem conforms_succ (n : ℕ) :
    conforms h1 h2 s1 s2 (n+1) = conformsStep h1 h2 s1 s2 (conforms h1 h2 s1 s2 n) := rfl
theorem cap_agree (n L : ℕ) (t : Raw sz Bool) (es : History sz)
    (rel : D → Bool) (ok : conforms h1 h2 s1 s2 n (c.proj x decode t es rel).player L) :
    c.prefixOf x decode h1 s1 n t es rel L =
      c.prefixOf x decode h2 s2 n t es rel L := by
  induction n generalizing L t es rel with
  | zero => rfl
  | succ n ih =>
    rw [conforms_succ] at ok
    cases t with
    | done => rfl
    | ask q k =>
      rw [ask_proj] at ok
      let a := c.prefixOf x decode h1 s1 n
      let b := c.prefixOf x decode h2 s2 n
      change c.prefixAsk x h1 (decode q) q k a L es rel =
        c.prefixAsk x h2 (decode q) q k b L es rel
      generalize decode q = j at ok ⊢
      cases j with
      | some p =>
        rcases p with ⟨z,m⟩
        rw [frame_branch] at ok
        let ans := fun o => (cached q es).getD (c.fiber es q (PublicRun.visible x rel) o)
        let go := fun (u : Post sz D) o =>
          ((Raw.ask q k,es),rel) :: u (k (ans o)) (.read q (ans o) :: es) rel L
        change go a (h1 (z,m)) = go b (h2 (z,m))
        have he : h1 (z,m) = h2 (z,m) := ok.1
        rw [he]
        exact congrArg (List.cons ((Raw.ask q k,es),rel)) (ih L (k (ans (h2 (z,m)))) (.read q (ans (h2 (z,m))) :: es) rel ok.2)
      | none =>
        rw [ordinary_branch] at ok
        let v := (cached q es).getD (c.other es q (PublicRun.visible x rel))
        exact congrArg (List.cons ((Raw.ask q k,es),rel)) (ih L (k v) (.read q v :: es) rel ok)
    | sign m k =>
      cases L with
      | zero => rfl
      | succ L =>
        rw [sign_proj,sign_branch] at ok
        let y := fun i => rel i || c.grant es m i
        let ans := c.payload es m (PublicRun.visible x y)
        let go := fun (u : Post sz D) o =>
          ((Raw.sign m k,es),rel) :: u (k (ans o)) (.issue m (ans o) :: es) y L
        change go (c.prefixOf x decode h1 s1 n) (s1 m) =
          go (c.prefixOf x decode h2 s2 n) (s2 m)
        have he : s1 m = s2 m := ok.1
        rw [he]
        let v := ans (s2 m)
        exact congrArg (List.cons ((Raw.sign m k,es),rel)) (ih L (k v) (.issue m v :: es) y ok.2)
#print axioms cap_agree
end Channel
end
end Uniform2754.Compiler

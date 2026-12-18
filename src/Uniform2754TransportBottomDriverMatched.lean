import Uniform2754TransportBottomDriverRestore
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
set_option maxHeartbeats 60000
set_option maxRecDepth 1200
set_option exponentiation.threshold 10000
attribute [local irreducible] frame Channel.digestAt Channel.signedAt
namespace Channel
variable {sz : Sizes} {D : Type} (c : Channel sz D)
    (d : Dig) (r : Starts) (T : DigTab)
variable (x : D → Label)

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false
abbrev Prefix (sz : Sizes) (D : Type) := ℕ → History sz → (D → Bool) → List (RunState sz D)
def prefixAsk (h : Salt × Message → Option Answer) (kind : Option (Salt × Message)) (q : Query)
    (k : BitVec 256 → Raw sz Bool) (prev : Post sz D) (L : ℕ) (es : History sz) (rel : D → Bool) :=
  let v := PublicRun.visible x rel
  match kind with
  | some z =>
    let a := (cached q es).getD (c.fiber es q v (h z))
    ((Raw.ask q k,es),rel) :: prev (k a) (.read q a :: es) rel L
  | none =>
    let a := (cached q es).getD (c.other es q v)
    ((Raw.ask q k,es),rel) :: prev (k a) (.read q a :: es) rel L

variable (decode : Query → Option (Salt × Message))
def proj : Raw sz Bool → Branch sz D :=
  Raw.rec (motive:=fun _ => Branch sz D) (fun a es _ => Trace.done (a,es))
    (fun q _ next => c.hashBranch x (decode q) q next) (fun m _ next => c.signBranch x m next)
theorem ask_proj (q : Query) (k : BitVec 256 → Raw sz Bool) :
    c.proj x decode (.ask q k) = c.hashBranch x (decode q) q (fun v => c.proj x decode (k v)) := rfl
theorem sign_proj (m : Message) (k : Option (Signature sz) → Raw sz Bool) :
    c.proj x decode (.sign m k) = c.signBranch x m (fun v => c.proj x decode (k v)) := rfl

def step (h : Salt × Message → Option Answer) (s : Message → Option (Salt × Answer)) (prev : Post sz D)
    (t : Raw sz Bool) (es : History sz) (rel : D → Bool) (L : ℕ) : List (RunState sz D) :=
  match t with
  | .done _ => []
  | .ask q k => c.prefixAsk x h (decode q) q k prev L es rel
  | .sign m k => match L with
    | 0 => []
    | l+1 =>
      let y := fun i => rel i || c.grant es m i
      let a := c.payload es m (PublicRun.visible x y) (s m)
      ((.sign m k,es),rel) :: prev (k a) (.issue m a :: es) y l

def prefixOf (h : Salt × Message → Option Answer) (s : Message → Option (Salt × Answer)) : ℕ → Post sz D :=
  Nat.rec (motive := fun _ => Post sz D) (fun _ _ _ _ => []) (fun _ => c.step x decode h s)

theorem prefix_succ (h : Salt × Message → Option Answer) (s : Message → Option (Salt × Answer)) (n : ℕ) :
    c.prefixOf x decode h s (n+1) = c.step x decode h s (c.prefixOf x decode h s n) := rfl

#print axioms prefix_succ
end Channel
end
end Uniform2754.Compiler

import Uniform2754TransportBottomDriverAlign
import Alias29ColumnSync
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
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame

structure Channel (sz : Sizes) (D : Type) where
  grant : History sz → Message → D → Bool
  payload : History sz → Message → View D → Option (Salt × Answer) → Option (Signature sz)
  fiber : History sz → Query → View D → Option Answer → BitVec 256
  other : History sz → Query → View D → BitVec 256

namespace Channel
variable {sz : Sizes} {D : Type} (c : Channel sz D)
    (d : Dig) (r : Starts) (T : DigTab)

def service : Service sz D where
  grant := c.grant
  sign es m v := c.payload es m v (opening d r T m)
  answer es q v := match frame q with
    | none => c.other es q v
    | some z => c.fiber es q v (T z)

variable (x : D → Label)
/-- The terminal value contains the exact result and the entire reverse
request log. Projection to the player forgets addresses of ordinary reads,
but the callbacks retain them through verifier execution. -/
abbrev Branch (sz : Sizes) (D : Type) := History sz → (D → Bool) → Trace (Bool × History sz)
def hashBranch (kind : Option (Salt × Message)) (q : Query) (next : BitVec 256 → Branch sz D) (es : History sz) (rel : D → Bool) :=
  let v := PublicRun.visible x rel
  match kind with
  | some (s,m) => Trace.digest s m fun o =>
    let a := (cached q es).getD (c.fiber es q v o)
    next a (.read q a :: es) rel
  | none =>
    let a := (cached q es).getD (c.other es q v)
    Trace.other (next a (.read q a :: es) rel)
def signBranch (m : Message) (next : Option (Signature sz) → Branch sz D) (es : History sz)
    (rel : D → Bool) :=
  Trace.sign m fun o =>
    let avail := fun i => rel i || c.grant es m i
    let a := c.payload es m (PublicRun.visible x avail) o
    next a (.issue m a :: es) avail

def project : Raw sz Bool → Branch sz D :=
  Raw.rec (motive:=fun _ => Branch sz D) (fun a es _ => Trace.done (a,es))
    (fun q _ next => c.hashBranch x (frame q) q next) (fun m _ next => c.signBranch x m next)

theorem ask_project (q : Query) (k : BitVec 256 → Raw sz Bool) :
    c.project x (.ask q k) = c.hashBranch x (frame q) q (fun v => c.project x (k v)) := rfl
theorem sign_project (m : Message) (k : Option (Signature sz) → Raw sz Bool) :
    c.project x (.sign m k) = c.signBranch x m (fun v => c.project x (k v)) := rfl

abbrev CoreState := Core Salt Message Answer
abbrev RunState (sz : Sizes) (D : Type) := Session sz × (D → Bool)

/-- Replay of the eager digest core with the actual session alongside it. -/
abbrev Ledger (sz : Sizes) (D : Type) := ℕ → RunState sz D → CoreState → CoreState × ℕ

def tickAsk (q : Query) (kind : Option (Salt × Message)) (prev : Ledger sz D) (L : ℕ)
    (f : BitVec 256 → Raw sz Bool) (es : History sz) (rel : D → Bool) (b : CoreState) :=
  let v := PublicRun.visible x rel
  match kind with
  | some (z,m) =>
    let a := (cached q es).getD (c.fiber es q v (T (z,m)))
    prev L ((f a,.read q a :: es),rel) (askHash d r T z m b)
  | none =>
    let a := (cached q es).getD (c.other es q v)
    let rest := prev L ((f a,.read q a :: es),rel) b
    (rest.1,rest.2+1)

def tickSign (m : Message) (prev : Ledger sz D) (L : ℕ)
    (f : Option (Signature sz) → Raw sz Bool) (es : History sz) (rel : D → Bool) (b : CoreState) :=
  match L with
  | 0 => (b,0)
  | L+1 =>
    let avail := fun i => rel i || c.grant es m i
    let a := c.payload es m (PublicRun.visible x avail) (opening d r T m)
    prev L ((f a,.issue m a :: es),avail) (askSign d r T m b)

def tick (prev : Ledger sz D) (L : ℕ) (s : RunState sz D) (b : CoreState) :=
  match s.1.1 with
  | .done _ => (b,0)
  | .ask q k => c.tickAsk d r T x q (frame q) prev L k s.1.2 s.2 b
  | .sign m k => c.tickSign d r T x m prev L k s.1.2 s.2 b

def track : ℕ → Ledger sz D :=
  Nat.rec (motive:=fun _ => Ledger sz D) (fun _ _ b => (b,0))
    (fun _ prev => c.tick d r T x prev)

theorem track_step (n : ℕ) :
    c.track d r T x (n+1) = c.tick d r T x (c.track d r T x n) := rfl
end Channel
end
end Uniform2754.Compiler

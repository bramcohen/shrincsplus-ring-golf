import Uniform2754TransportBottomDriverExact
import Uniform2754TransportBottomDriverRecognize
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
abbrev History (sz : Sizes) := List (Event sz)
abbrev Session (sz : Sizes) := Raw sz Bool × History sz
abbrev View (D : Type) := D → Option Label
structure Service (sz : Sizes) (D : Type) where
 grant : History sz → Message → D → Bool
 sign : History sz → Message → View D → Option (Signature sz)
 answer : History sz → Query → View D → BitVec 256
variable {sz : Sizes} {D : Type}
def cached (q : Query) : History sz → Option (BitVec 256)
 | [] => none
 | .issue _ _ :: es => cached q es
 | .read j v :: es => if j = q then some v else cached q es
def addr (q : Query) := if q.1 = 0 then q.2.toNat else 2^512
def request : Session sz → ℕ
 | (.ask q _,_) => addr q
 | _ => 2^512
namespace Service
variable (p : Service sz D)
def offer : Session sz → D → Bool
 | (.sign m _,es) => p.grant es m
 | _ => fun _ => false
def next : Session sz → View D → Session sz
 | (.done a,es), _ => (.done a,es)
 | (.ask q k,es), v =>
   let r := (cached q es).getD (p.answer es q v)
   (k r,.read q r :: es)
 | (.sign m k,es), v =>
   let r := p.sign es m v
   (k r,.issue m r :: es)
def machine (t : Raw sz Bool) : PublicRun D (Session sz) :=
 ⟨(t,[]),request,p.offer,p.next⟩
end Service
variable (pg : Programs sz) (sk : SecretKey) (h : Hash)
def honest : Session sz → Session sz
 | (.done a,es) => (.done a,es)
 | (.ask q k,es) => (k (h q),.read q (h q) :: es)
 | (.sign m k,es) =>
   let r := evalWithAnswerFn h (pg .sign (sk,m))
   (k r,.issue m r :: es)
def follow (p : Service sz D) (s : Session sz × (D → Bool)) :=
 (honest pg sk h s.1, fun i => s.2 i || p.offer s.1 i)
def walk (p : Service sz D) (s : Session sz × (D → Bool)) :
    ℕ → Session sz × (D → Bool)
 | 0 => s
 | n+1 => walk p (follow pg sk h p s) n
def real (p : Service sz D) (t : Raw sz Bool) :=
 walk pg sk h p ((t,[]),fun _ => false)
end
end Uniform2754.Compiler

import Uniform2754TransportBottomDriverOuterPositionRate
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
variable {sz : Sizes} {D : Type} (srv : Service sz D) (t : Raw sz Bool) (x : D → Label)
def code : Event sz → ℕ
  | .read q _ => addr q
  | .issue .. => 2^512
def record (n : ℕ) := (((srv.machine t).run x n).1.2.reverse.map code)
theorem more (es : History sz) (e : Event sz) :
    ((e :: es).reverse.map code) = es.reverse.map code ++ [code e] := by
  rw [List.reverse_cons,List.map_append]; rfl
theorem next_code (j : ℕ) (s : Session sz × (D → Bool))
    (h : Active s.1.1 → s.1.2.length = j) :
    let pre := s.1.2.reverse.map code
    let post := ((srv.machine t).step x s).1.2.reverse.map code
    (post = pre ∧ request s.1 = 2^512) ∨
      (post = pre ++ [request s.1] ∧ pre.length = j) := by
  rcases s with ⟨⟨b,es⟩,r⟩
  cases b with
  | done => exact Or.inl ⟨rfl,rfl⟩
  | ask | sign =>
    right
    constructor
    · exact more es _
    · change (es.reverse.map code).length = j
      rw [List.length_map,List.length_reverse]
      exact h trivial
theorem append_code (j : ℕ) :
    let a := ((srv.machine t).action j).view x
    (record srv t x (j+1) = record srv t x j ∧ a.2 = 2^512) ∨
      (record srv t x (j+1) = record srv t x j ++ [a.2] ∧ (record srv t x j).length = j) :=
  next_code srv t x j _ (current srv t x j).2
theorem address_of (j n : ℕ) (hj : j < n)
    (live : (((srv.machine t).action j).view x).2 ≠ 2^512) :
    (record srv t x n)[j]? = some (((srv.machine t).action j).view x).2 := by
  induction n, hj using Nat.le_induction with
  | base =>
    rcases append_code srv t x j with h | ⟨h,len⟩
    · exact (live h.2).elim
    rw [h,List.getElem?_append_right len.le,len,Nat.sub_self]
    rfl
  | succ k hk ih =>
    rcases append_code srv t x k with h | ⟨h,len⟩
    · rwa [h.1]
    rw [h,List.getElem?_append_left (by rw [len]; omega)]
    exact ih
#print axioms address_of
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

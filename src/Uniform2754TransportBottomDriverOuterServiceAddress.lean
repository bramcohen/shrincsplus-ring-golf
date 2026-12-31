import Uniform2754TransportBottomDriverOuterServiceFamily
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
namespace Services
open Uniform2754.Calls
def positionOf (k : Cell) (p : Position) : Prop :=
 (∃ r : Wire.Ring, r.packet = k.val ∧ r.p = p) ∨
  (∃ r : Wire.Root, r.packet = k.val ∧ r.p = p)
def agreesAt (p : Place) (U T : Table) :=
 ∀ k, positionOf k (Wire.widen p) → U k = T k
end Services
namespace Services
open Uniform2754.Calls
variable {U T : Table} {p : Place} (loc : agreesAt p U T) (m : Width) (b : Base)
include loc
end Services
namespace Services
variable {P X V : Type} [DecidableEq P] (select : X → P)
def diagonal (r : P → X → V) (x : X) := r (select x) x
def transpose (z : (X → V) × (P → X → V)) : (X → V) × (P → X → V) :=
 (diagonal select z.2,fun p x => if select x = p then z.1 x else z.2 p x)
variable [DecidableEq X] [Fintype P] [Fintype X] [Fintype V]
def replicas (S : Finset (X → V)) : Finset (P → X → V) :=
 univ.filter fun r => ∀ p, r p ∈ S
def Stable (S : Finset (X → V)) : Prop :=
 ∀ T ∈ S, ∀ r ∈ replicas (P:=P) S,
   transpose select (T,r) ∈ S ×ˢ (replicas S)
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

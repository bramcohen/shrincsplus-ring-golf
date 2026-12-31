import Uniform2754TransportBottomDriverOuterServiceCopied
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
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)
def MenuConsistent (H : Hash) (V : Table) : Prop :=
 ∀ p, actualMask c ss V p → ∀ q, selectedRegion (physicalLayout (ss p).m p) q →
   ∀ k : Menu.Transport.Cell, addr q = k.val → H q = BitVec.ofFin (V k)
variable (V : Table) (H : Hash) (cp : Coupled c ss U d V) (ok : MenuConsistent c ss H V)
 (i : Fin n) (q : Query) (t : BitVec 256 → Raw sz Bool) (es : History sz)
 (eq : snapshot c ss U d i.val = (.ask q t,es)) (fresh : cached q es = none)
include cp ok eq fresh
end Services
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)
def inside (q : Query) : Prop :=
 ∃ p, (∃ y, (core c (ss p) p).actual U (ss p).fuel y) ∧ selectedRegion (physicalLayout (ss p).m p) q
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

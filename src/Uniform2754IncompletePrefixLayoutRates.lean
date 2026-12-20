import Uniform2754IncompletePrefixConcrete
import Uniform2754IncompletePrefixForget
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
variable {d : ↥(Layout.catalog j k L q)} {s : ↥(snapshots j k q)}

def plain (d : ↥(Layout.catalog j k L q)) :=
  Layout.attach d ⟨fun _ => True,fun _ _ => True⟩

def flat (d : ↥(Layout.catalog j k L q)) := (plain d).rate k j L

theorem liftRate (i : Fin q) (z : Spot) :
    prices (d,s) i z ≤ flat d i z := (actual (d,s)).rateLe i z

theorem flatNN (d : ↥(Layout.catalog j k L q)) (i : Fin q) (z : Spot) :
    0 ≤ flat d i z := (plain d).rateNN i z

theorem liftColumn (b : Finset Spot) :
    columns (prices (d,s)) b ≤ columns (flat d) b := by
  unfold columns
  exact sum_le_sum fun _ _ => prod_le_prod (fun _ _ => (actual (d,s)).rateNN _ _)
    (fun _ _ => liftRate _ _)

theorem flatColumnNN (d : ↥(Layout.catalog j k L q)) (b : Finset Spot) :
    0 ≤ columns (flat d) b :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => flatNN d _ _

#print axioms liftColumn
#print axioms flatColumnNN
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

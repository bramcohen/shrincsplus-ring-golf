import Uniform2754IncompletePrefixSlice
import Uniform2754IncompletePrefixTabulate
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

namespace Stem.Layout
variable (j : Fin 44) (k : Fin 3) (hn : 0 < q) (f : FrameOf)

abbrev Row (j : Fin 44) (k : Fin 3) (hn : 0 < q) :=
  Σ x : Ticket, ↥(Stopped.family k x hn j.isLt)

def physicalRows (j : Fin 44) (k : Fin 3) (hn : 0 < q) (f : FrameOf) : Ledger q :=
  Ledger.tabulate
    (fun a : Row j k hn => sliceWeight j k a.1 f a.2.val / (Fintype.card Ticket : ℚ))
    (fun a => a.2.val.state.fee)
    (fun a => div_nonneg (sliceNN j k a.1 f _) (by positivity))
    (fun a => a.2.val.floor)

theorem rowSum (fn : (Fin q → ℚ) → ℚ) :
    ∑ i, (physicalRows j k hn f).mass i * fn ((physicalRows j k hn f).rate i) =
      avg (fun x : Ticket => ∑ z ∈ Stopped.family k x hn j.isLt,
        sliceWeight j k x f z * fn z.state.fee) := by
  unfold physicalRows
  rw [Ledger.tabulateSum _ _ _ _ fn,Fintype.sum_sigma,avg,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [←Finset.sum_attach (Stopped.family k x hn j.isLt),sum_div]
  refine sum_congr rfl fun z _ => ?_
  exact div_mul_eq_mul_div _ _ _

#print axioms rowSum
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

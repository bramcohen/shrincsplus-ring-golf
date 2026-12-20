import Uniform2754IncompletePrefixPhysicalRows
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
variable (j : Fin 44) (k : Fin 3) (hn : 0 < q)

def allRows (j : Fin 44) (k : Fin 3) (hn : 0 < q) : Ledger q :=
  Ledger.tabulate
    (fun a : Row j k hn => a.2.val.weight / (Fintype.card Ticket : ℚ))
    (fun a => a.2.val.state.fee)
    (fun a => div_nonneg (a.2.val.weight_eq.symm ▸ probNN _) (by positivity))
    (fun a => a.2.val.floor)

theorem allMoment (m : ℕ) : (allRows j k hn).moment m =
    avg (fun x : Ticket => Stopped.moment (Stopped.family k x hn j.isLt) m) := by
  unfold Ledger.moment allRows Stopped.moment
  rw [Ledger.tabulateSum _ _ _ _ (fun r => orderedCost univ r m),Fintype.sum_sigma,avg,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [←Finset.sum_attach (Stopped.family k x hn j.isLt),sum_div]
  refine sum_congr rfl fun z _ => ?_
  exact div_mul_eq_mul_div _ _ _

#print axioms allMoment
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

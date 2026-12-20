import Uniform2754IncompletePrefixMoment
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

namespace Stem.Ledger
variable {ι : Type} [Fintype ι] (w : ι → ℚ) (r : ι → Fin q → ℚ)
  (nn : ∀ x, 0 ≤ w x) (low : ∀ x i, 1/2048 ≤ r x i)

def tabulate (w : ι → ℚ) (r : ι → Fin q → ℚ)
    (nn : ∀ x, 0 ≤ w x) (low : ∀ x i, 1/2048 ≤ r x i) : Ledger q where
  count := Fintype.card ι
  mass i := w ((Fintype.equivFin ι).symm i)
  rate i := r ((Fintype.equivFin ι).symm i)
  nn i := nn ((Fintype.equivFin ι).symm i)
  floor i := low ((Fintype.equivFin ι).symm i)

theorem tabulateSum (fn : (Fin q → ℚ) → ℚ) :
    ∑ i, (tabulate w r nn low).mass i * fn ((tabulate w r nn low).rate i) =
      ∑ x, w x * fn (r x) :=
  Equiv.sum_comp (Fintype.equivFin ι).symm (fun x => w x * fn (r x))

#print axioms tabulateSum
end Stem.Ledger
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

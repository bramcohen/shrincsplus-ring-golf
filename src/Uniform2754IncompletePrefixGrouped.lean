import Uniform2754IncompletePrefixPopulation
import Uniform2754IncompletePrefixLayoutRates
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
variable {d : ↥(Layout.catalog j k L q)}

def grouped (b : ↥(Layout.catalog j k L q) → ℚ) :=
  ∑ d, probability (population d) * b d

theorem groupPrice (f : Index j k L q → ℚ)
    (b : ↥(Layout.catalog j k L q) → ℚ)
    (nn : ∀ d, 0 ≤ b d) (cap : ∀ d s, f (d,s) ≤ b d) :
    ∑ x, (primary x).mass * f x ≤ grouped b := by
  rw [Fintype.sum_prod_type,grouped]
  refine sum_le_sum fun d _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (populationBound d) (nn d))
  rw [sum_mul]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (cap d s)
    (mul_nonneg (probNN _) (probNN _))

theorem groupColumns (j : Fin 44) (k : Fin 3) (L q : ℕ) (s : Finset Spot) :
    totalColumn (fun x : Index j k L q => primary x) (fun _ => 1) prices s ≤
      grouped (fun d : ↥(Layout.catalog j k L q) => columns (flat d) s) := by
  simp only [totalColumn,NNRat.coe_one,one_mul]
  exact groupPrice (fun x => columns (prices x) s) (fun d => columns (flat d) s)
    (fun d => flatColumnNN d s) (fun _ _ => liftColumn s)

#print axioms groupColumns
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

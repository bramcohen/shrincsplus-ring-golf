import Uniform2754IncompletePrefixSum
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
variable {u : Stem q} {h : ℕ} {S : Finset (Finset Spot)}

abbrev Assign (S : Finset (Finset Spot)) (q : ℕ) := Σ s : ↥S, ↥s.val ↪ Fin q

def entry (u : Stem q) (S : Finset (Finset Spot)) (i : Assign S q) :=
  u.box i.2 1

def price (S : Finset (Finset Spot)) (R : Roots) (p : Fin q → Spot → ℚ) (r : ℕ) : ℚ :=
  ∑ s ∈ S, columns p s * spotMarks R s r

theorem Rates.entries {p : Fin q → Spot → ℚ} (rate : u.Rates k t (slotsHere u.g h) p)
    (sub : ∀ s ∈ S, s ⊆ slotsHere u.g h) (R : Roots) {r : ℕ}
    (zero : 0 < r → labelPrice R r 0 = 0) :
    ∑ i, (u.entry S i).mass k t * marksAt R (u.entry S i).D r ≤ u.mass * price S R p r := by
  rw [Fintype.sum_sigma,price,mul_sum,←Finset.sum_attach S]
  refine sum_le_sum fun s _ => ?_
  have rs : u.Rates k t s.val p := fun i z hz => rate i z (sub _ s.property hz)
  rw [columns,sum_mul,mul_sum]
  refine sum_le_sum fun a _ => ?_
  simpa only [entry,NNRat.coe_one,one_mul] using rs.charge a 1 R zero

#print axioms Rates.entries
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

import Uniform2754IncompletePrefixOutlineTotal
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
local instance : DecidableEq Outline := Classical.decEq _

def Covers (j : Fin 44) (k : Fin 3) (L q : ℕ) (S : Finset Outline) :=
  ∀ d : ↥(catalog j k L q), outline (plan d) ∈ S

theorem Covers.subset {S : Finset Outline} (ok : Covers j k L q S) :
    outlines j k L q ⊆ S := by
  intro o h
  obtain ⟨d,_,rfl⟩ := mem_image.mp h
  exact ok d

theorem Covers.bound {S : Finset Outline} (ok : Covers j k L q S)
    {a : Outline → ℚ} (nn : ∀ o ∈ S, 0 ≤ a o) :
    ∑ o ∈ outlines j k L q, a o ≤ ∑ o ∈ S, a o :=
  sum_le_sum_of_subset_of_nonneg ok.subset fun o h _ => nn o h

#print axioms Covers.bound
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

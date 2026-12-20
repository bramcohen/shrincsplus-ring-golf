import Uniform2754IncompletePrefixTwoReturns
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
namespace Stem.Layout

def returnSets (q : ℕ) (l : List Spot) : Finset (Finset Spot) :=
  ((range 3).biUnion fun i => (l.toFinset.filter fun z => z.1 = 10).powersetCard i).filter
    fun s => GapEdges.legal l s ∧ (l.toFinset \ s).card ≤ q

theorem seenMem {xs : OrbitLimits.Demand q} (ok : GapEdges.Regular xs) :
    GapEdges.seen xs ∈ returnSets q (xs.map Cover.forget) := by
  have count := congrArg Finset.card ok.firsts
  rw [card_image_of_injOn ok.headInj] at count
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨(GapEdges.seen xs).card,
    mem_range.mpr (Nat.lt_succ_of_le (twoReturns ok)),mem_powersetCard.mpr ⟨?_,rfl⟩⟩,
    ok.matching,?_⟩
  · intro z hz
    exact mem_filter.mpr ⟨ok.subset hz,(ok.matching.2.2 z hz).1⟩
  rw [←count]
  exact (card_le_univ _).trans (by simp)

#print axioms seenMem
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

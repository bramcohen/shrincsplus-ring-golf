import Uniform2754CarrierWordBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.WordPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ} (j : Fin 11) (Y : Fin n → Run)


open Colors CarrierFinite

def wordProduct (W : RankWord) (F : Run → ℚ) :=
  (W.1.map F).prod * (W.2.map F).prod

theorem ribbonProduct (S : Finset (Fin n)) (F : Run → ℚ) :
    ((ribbon Y S).map F).prod = ∏ i∈S,F (Y i) := by
  have eq : (S.sort (·≤·)).toFinset = S := by ext; simp
  rw [ribbon,List.map_map,←List.prod_toFinset _ (S.sort_nodup (·≤·)),eq]
  rfl

variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {x : Colors.Chart n}

theorem chartProduct (h : x.real g q f d M z) (F : Run → ℚ) (dark : F .dark=1) :
    (∏ i,F (x.run i)) = wordProduct (runs (rankKey (anon z x).strip)) F := by
  have dis : Disjoint (find z .centered) (x.new z) := by
    apply disjoint_left.mpr
    intro i hi hj
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp (mem_inter.mp hj).1).2
    exact Lane.noConfusion (a.symm.trans b)
  change _ = ((ribbon x.run (find z .centered)).map F).prod *
    ((ribbon x.run (x.new z)).map F).prod
  rw [ribbonProduct,ribbonProduct,←prod_union dis,←participants_eq h]
  symm
  apply prod_subset (subset_univ _)
  intro i _ outside
  have hr : x.run i = .dark := by simpa [participants] using outside
  rw [hr,dark]

#print axioms chartProduct
end Coins.Account.WordPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

import Uniform2754OrderedRunPools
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

open Rolling CarrierAccept
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

variable {x : Colors.Chart n}

def survival (r : Run) := takeBit ((r.atSlot 3).live=true)

theorem ends (r : Run) (vs : List Visit) :
    takeBit ((view r vs).finishes=true) = survival r := by
  by_cases e : r=.dark
  · subst r
    cases vs with
    | nil => rfl
    | cons a l =>
      by_cases a1 : a.now <;> simp [view,a1,Operation.finishes,survival,Run.atSlot,Reentry.Event.live]
  cases a : (r.atSlot 0).central <;> cases b : (r.atSlot 3).live <;>
    simp [view,e,a,b,Operation.finishes,survival]

theorem centerLen (h : x.real g q f d M z) :
    (anon z x).strip.centers.length = x.w.k := by
  obtain ⟨b,av,rfl⟩ := h
  have eq := congrArg Census.centers (chartLaw av).2.2.1
  simp only [anon,ribbon,List.length_map,Finset.length_sort,findCard]
  exact eq.symm

theorem freshLen (h : x.real g q f d M z) :
    (anon z x).strip.fresh.length = x.w.fresh := by
  simp only [anon,ribbon,List.length_map,Finset.length_sort]
  exact (mem_powersetCard.mp (fresh_size h)).2

theorem ribbonSum (S : Finset (Fin n)) :
    ((ribbon Y S).map survival).sum = ∑ i∈S,survival (Y i) := by
  have eq : (S.sort (·≤·)).toFinset = S := by ext; simp
  rw [ribbon,List.map_map,←List.sum_toFinset _ (S.sort_nodup (·≤·)),eq]
  rfl

theorem finishCount (h : x.real g q f d M z) :
    ((anon z x).strip.centers.map survival).sum + ((anon z x).strip.fresh.map survival).sum =
      x.w.survivors := by
  have dis : Disjoint (find z .centered) (x.new z) := by
    apply disjoint_left.mpr
    intro i hi hj
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp (mem_inter.mp hj).1).2
    exact Lane.noConfusion (a.symm.trans b)
  simp only [anon,ribbonSum,←sum_union dis,←participants_eq h]
  trans ∑ i,survival (x.run i)
  · apply sum_subset (subset_univ _)
    intro i _ outside
    have hr : x.run i = .dark := by simpa [participants] using outside
    rw [hr]
    rfl
  obtain ⟨b,_,rfl⟩ := h
  exact sum_congr rfl fun i _ => (ends (b.Y.run i) (b.Y.demo.visits g d i)).symm

#print axioms centerLen
#print axioms finishCount
end Coins.Account.WordPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

import Uniform2754HighSourceOrderedEventOrdEarlySpanWalk
import Uniform2754HighSourceOrderedEventOrdEarlyPriceDays

/-! Build a partition and the matching list of input tables from
the three lists of checked span endpoints. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

namespace Partition

def dayOrder : Fin 3 ≃ ↥days where
  toFun i := ⟨⟨11+i.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩⟩
  invFun i := ⟨i.val.val-11,by have h := (mem_filter.mp i.property).2; omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by
    have h := (mem_filter.mp i.property).2
    apply Subtype.ext
    apply Fin.ext
    dsimp
    omega

def inputs (r : Receipt) : Blocks.Inputs :=
  ⟨dayOrder,fun i => Skeleton.part r i.val.val⟩

theorem tables (r : Receipt) :
    (inputs r).factors = r.steps.map Scan.Input.factor := by
  rw [Blocks.Inputs.factors,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [← List.map_append,← List.map_append]
  exact congrArg (List.map Scan.Input.factor) ((List.append_assoc _ _ _).symm.trans (Skeleton.part_eq r))

variable {b : ℕ → Bool} {xs : List _root_.Uniform2754.EarlyReplay.Label}
  {ls : List (List Skeleton.Span)} {r : Receipt}

def spans (ls : List (List Skeleton.Span)) (i : ↥days) := ls.getD (i.val.val-11) []

def part (ls : List (List Skeleton.Span)) (i : ↥days)
    (j : Fin (Skeleton.width i.val.val+1)) := (spans ls i).getD j.val ⟨0,0⟩

theorem day (h : Skeleton.partition b xs ls r) (i : ↥days) :
    Skeleton.dayCheck b xs i.val.val (spans ls i) ((inputs r).day i) :=
  Skeleton.day_of_partition h (mem_filter.mp i.property).2.1 (mem_filter.mp i.property).2.2

theorem span_list (h : Skeleton.partition b xs ls r) (i : ↥days) :
    List.ofFn (part ls i) = spans ls i := by
  have hd := day h i
  simp only [Skeleton.dayCheck,Bool.and_eq_true,beq_iff_eq] at hd
  have he := hd.1.1.1
  apply List.ext_getElem
  · rw [List.length_ofFn,he]
  intro j _ hj
  simp only [List.getElem_ofFn,part,List.getD,List.getElem?_eq_getElem hj,Option.getD_some]

def blocks (path : ℕ → Site) (bit : ℕ → Bool) (h : Skeleton.partition b xs ls r) :
    Blocks (fullRoots path bit) where
  n i := Skeleton.width i.val.val
  root i := rt path bit (i.val.val-1)
  sites i j := spanSites (rt path bit (i.val.val-1)) (part ls i j)
  mem i := by
    have hh := (mem_filter.mp i.property).2
    rw [fullRoots,if_pos (by omega)]
    exact mem_singleton_self _
  cover i := by
    have hd := day h i
    simp only [Skeleton.dayCheck,Bool.and_eq_true] at hd
    have he := span_cover (rt path bit (i.val.val-1)) (spans ls i) hd.1.2
    rw [← span_list h i,List.map_ofFn] at he
    exact he

#print axioms blocks
#print axioms tables
end Partition
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early

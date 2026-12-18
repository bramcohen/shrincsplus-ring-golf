import Uniform2754OrdinaryHistoryProbePickBandsZero
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

variable {j : Band}

theorem emptyNeed : needMask false ∅ = ∅ := by
  ext
  simp only [needMask,mem_filter,notMem_empty]
  split <;> simp

def emptyStep (u b k : ℕ) (f : Fin 4 → Bool) (Q : ℕ → Paired.Local H)
    (g : H → Status) (a : ℕ) :=
  jointSum g u b f ∅ defer
    (Paired.History2754Arrival.kept (b:=b) k ∅ g fun r =>
      quoteWord b ∅ (Q (max a (Paired.History2754Arrival.count g r)) false false) g defer r) /
    (radix b:ℚ)^Fintype.card H

theorem directStep (direct : j.val < 3) (u b k : ℕ) (d : Fin 4)
    (C : RowCost H) (p a : ℕ) (g : H → Status) (f : Fin 4 → Bool) :
    step u b k f (run u k d C j p) false false g a =
      emptyStep u b k f (run u k d C j p) g a := by
  unfold step
  rw [sum_eq_single_of_mem ∅ (mem_univ _)]
  · have pp : pending ∅ = false := by simp [pending]
    have aa : Paired.paid false ∅ = false := by simp [Paired.paid]
    rw [emptyNeed,pp,aa]
    rfl
  intro m _ ne
  have aa : Paired.paid false m = true := by simp [Paired.paid,nonempty_iff_ne_empty.mpr ne]
  simp only [aa,jointSum,Paired.History2754Arrival.kept,quoteWord,badRun direct,
      mul_zero,ite_self,sum_const_zero,zero_div]

def first (d : Fin 4) := (Partial.missing d).filter fun m => Partial.due false d m = ∅

theorem directExit (direct : j.val < 3) (u k : ℕ) (d : Fin 4)
    (C : RowCost H) (a : ℕ) (g : H → Status) (x : Bits 4) :
    exit u k d C x false false g a j =
      max 0 (∑ m ∈ first d,mask g u k (stencil 7 x) ∅ m C false a j) := by
  unfold exit first
  congr 1
  rw [sum_filter]
  refine sum_congr rfl fun m _ => ?_
  split
  · rename_i he
    rw [he]
  exact badMask direct _ _ _ _ _ _ _ _ _ (.inr (nonempty_iff_ne_empty.mpr ‹_›))

#print axioms directStep
#print axioms directExit
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

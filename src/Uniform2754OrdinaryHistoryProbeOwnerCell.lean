import Uniform2754OrdinaryHistoryProbeOwnerJoint
import Uniform2754OrdinaryHistoryProbeSignedMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed
variable {D : Type} [DecidableEq D] {d : D} {S V : Finset D}

theorem splitOne (h : d ∉ S) (f : Finset D → ℚ) :
    (∑ U ∈ (insert d S).powerset,f U) =
      ∑ U ∈ S.powerset,(f U+f (insert d U)) := by
  have a : ({d} : Finset D).powerset={∅,{d}} := by
    rw [←insert_empty_eq d,powerset_insert]
    simp
  have b : Disjoint S {d} := by simp [h]
  rw [←singleton_union,union_comm,subPairs b,a]
  apply sum_congr rfl
  intro U _
  simp

def term (g : D → ℚ × ℚ) (S V U : Finset D) :=
  ∏ i ∈ S,if i ∈ U then (g i).2 else if i ∈ V then 0 else (g i).1

def contrib (g : D → ℚ × ℚ) (S V : Finset D) (f : ℕ → ℚ) (n : ℕ) :=
  ∑ U ∈ S.powerset,term g S V U * f (n+(U \ V).card)

def booked (g : D → ℚ × ℚ) (V : Finset D) (i : D) :=
  if i ∈ V then ((g i).2,(0:ℚ)) else g i

theorem addTerm (g : D → ℚ × ℚ) (V U : Finset D) (h : d ∉ S) :
    term g (insert d S) V (insert d U) = (g d).2 * term g S V U := by
  rw [term,prod_insert h,if_pos (mem_insert_self _ _),term]
  apply congrArg ((g d).2 * ·)
  apply prod_congr rfl
  intro i hi
  have e : i≠d := fun t => h (t ▸ hi)
  simp only [mem_insert,e,false_or]

theorem countStep (U V : Finset D) (h : d ∉ U) :
    ((insert d U) \ V).card = (U \ V).card + if d ∈ V then 0 else 1 := by
  by_cases k : d ∈ V
  · have e : (insert d U) \ V = U \ V := by ext x;simp;grind
    rw [e,if_pos k,add_zero]
  have e : (insert d U) \ V = insert d (U \ V) := by ext x;simp;grind
  rw [e,card_insert_of_notMem (fun l => h (mem_sdiff.mp l).1),if_neg k]

#print axioms countStep
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

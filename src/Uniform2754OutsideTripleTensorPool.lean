import Uniform2754OutsideTripleTensorCover
import Uniform2754OutsideTripleSparseMenu
import Uniform2754OutsideTripleMajorNarrow
import Uniform2754OutsideTripleMajorGate
import Uniform2754OutsideTripleBalance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
noncomputable section
open Finset Contacts Batch Paths Major
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096

def cellSlot (j : ℕ) (c : Fin 4) := j+1+Major.stage c
def siteTest (k : Fin 3) (j : ℕ) (r : Ticket) (b : Fin 17) (c : Fin 4) (x : Site) :=
  (firstFrame k r j).atSite (Major.stage c) x (1024+Major.position b c)
def obligation (k : Fin 3) (j : ℕ) (r : Ticket) (b : Fin 17) (x : Ticket) :=
  if b.val=0 ∨ b.val=16 then ∃ c, siteTest k j r b c ((Event.path k x).site (cellSlot j c))
  else siteTest k j r b 0 ((Event.path k x).site (cellSlot j 0))
def slotCost (b : Fin 17) : ℚ :=
  if b.val=0 ∨ b.val=16 then 4/2048*(2050/2048) else 1/2048*(2050/2048)

theorem rare (k : Fin 3) (j : ℕ) (h : k.val+j=2) (r : Ticket) (b : Fin 17) (z : Terminal) :
    localCost k (obligation k j r b) z ≤ slotCost b * baseCost k z := by
  have ht (c) : cellSlot j c ≤ 29 := by have := stage_bounds c; unfold cellSlot; omega
  have hm (c) : Returns.marginal k (cellSlot j c) ≤ (1:ℚ)/2048 := by
    have e : j=2-k.val := by omega
    rw [e]
    fin_cases k <;> fin_cases c <;> decide +kernel
  have unique (c x y) (a : siteTest k j r b c x) (d : siteTest k j r b c y) : x=y :=
    determined a d
  unfold slotCost localCost obligation
  by_cases outside : b.val=0 ∨ b.val=16
  · simp only [if_pos outside]
    exact fourBound k (cellSlot j) ht hm (siteTest k j r b) unique z
  simp only [if_neg outside]
  have eq : Returns.marginal k (cellSlot j 0) = (1:ℚ)/2048 := by
    rw [show j=2-k.val by omega]
    fin_cases k <;> decide +kernel
  rw [←eq]
  exact sparsePoint k (ht 0) _ (unique 0) z

def cellRate (k : Fin 3) :=
  ((18:ℕ).descFactorial 17:ℚ) * (∏ i,slotCost i) * (Load.unitCap k * guardOnly 18)

theorem load18 (k : Fin 3) (j : ℕ) (h : k.val+j=2) :
    occurrenceCost (deepAt j) k 18 ≤ cellRate k := by
  apply coverPrice k (obligation k j) slotCost (deepAt j)
    (by intro i; unfold slotCost; split <;> norm_num) (rare k j h)
  intro a r d
  obtain ⟨v,w⟩ := Major.narrowAll d h
  refine ⟨d.1.2,v,?_⟩
  intro b
  obtain ⟨c,l,cn⟩ := w b
  unfold obligation
  split
  · exact ⟨c,l.2.2⟩
  have e := cn (by omega) (by omega)
  subst c
  exact l.2.2

def ceilCell (k : Fin 3) : ℚ :=
  (if k.val = 0 then 1469 else if k.val = 1 then 1176 else 39)/10^10
theorem paid18 (k : Fin 3) (j : ℕ) (h : k.val+j=2) :
    Load.commonPrice k 17 * occurrenceCost (deepAt j) k 18 * 10^6 ≤ ceilCell k := by
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (load18 k j h)
    (show 0 ≤ Load.commonPrice k 17 by unfold Load.commonPrice Load.common; positivity))
    (by norm_num : (0:ℚ) ≤ 10^6))
  fin_cases k <;> decide +kernel
end
noncomputable section
open Finset Contacts Batch
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

def due (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  Load.commonPrice k i * remaining j k i * 10^6

def unpaid (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  if i.val+1 < Major.threshold k.val j.val ∨ (k.val+j.val=2 ∧ i=17) then 0 else due j k i

def bill (j : Fin 44) (k : Fin 3) (i : Fin 28) : ℚ :=
  if k.val+j.val=2 ∧ i=17 then ceilCell k else 0

theorem invoice (j : Fin 44) (k : Fin 3) (i : Fin 28) :
    due j k i ≤ unpaid j k i + bill j k i := by
  unfold unpaid bill
  by_cases e : k.val+j.val=2 ∧ i=17
  · rw [if_pos e,if_pos (Or.inr e),zero_add]
    obtain ⟨s,rfl⟩ := e
    have a : ¬ covers j := by unfold covers; omega
    simp only [due,remaining,show ¬(17:Fin 28).val+1 ≤ 2 by decide,if_neg a,if_false]
    exact paid18 k j.val s
  rw [if_neg e,add_zero]
  split
  · rename_i h
    have z := Major.zero (h.resolve_right e)
    simp [due,remaining,z]
  exact le_rfl

theorem pooled :
    tableCost otherLayers * 10^6 ≤
      (∑ j, ∑ k, ∑ i, unpaid j k i) + 2684/10^10 := by
  have h : (∑ j, ∑ k, ∑ i, bill j k i) = 2684/10^10 := by
    have e (j : Fin 44) (k : Fin 3) :
        (∑ i,bill j k i) = if k.val+j.val=2 then ceilCell k else 0 := by
      by_cases t : k.val+j.val=2 <;> simp [bill,t]
    simp_rw [e]
    decide +kernel
  rw [remainingSum,←h,←sum_add_distrib,sum_mul]
  apply sum_le_sum
  intro j _
  rw [tableCost,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  rw [sum_mul,←sum_add_distrib]
  exact sum_le_sum fun i _ => invoice j k i
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor

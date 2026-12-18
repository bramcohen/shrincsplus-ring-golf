import Uniform2754OutsideTripleTensorCover
import Uniform2754OutsideTripleSparseMenu
import Uniform2754OutsideTripleMajorNarrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
open Finset Contacts Batch Paths Major
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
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

#print axioms paid18
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor

import Uniform2754HighSourceOrderedEventOrdSourceSibling
import Uniform2754HighSourceOrderedEventOrdSourceResidue

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def first (a g : ℕ) := a-(g+1)
def level (a g : ℕ) := g+1-a
def lengthAt (a g : ℕ) := 11-level a g

theorem depths {a g : ℕ} (ha : a ≤ 6) (hg : g < a+10) :
    first a g + lengthAt a g ≤ 18 ∧ level a g + lengthAt a g ≤ 11 := by
  unfold first lengthAt level
  omega

theorem indices (a g i : ℕ) :
    g+(first a g+i+1) = a+(level a g+i) := by
  unfold first level
  omega

theorem starts {tc G g v a : ℕ} (ha : a < G) (hc : Compatible tc G g v) (x : ℕ) :
    ∃ j < 2^width G g, startAt (sibling v) x (first a g) (level a g) =
      (startAt (baseSibling tc G g) x (first a g) (level a g) + j)%2049 := by
  obtain ⟨j,hj,he⟩ := sibling_range hc
  refine ⟨j,hj,?_⟩
  have hm : j*2^first a g = j := by
    rcases lt_or_ge g G with h|h
    · rw [show width G g = 0 by unfold width; omega,pow_zero] at hj
      rw [show j = 0 by omega,zero_mul]
    rw [show first a g = 0 by unfold first; omega,pow_zero,mul_one]
  unfold startAt
  rw [he,add_mul,hm,residue_add]

#print axioms starts
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

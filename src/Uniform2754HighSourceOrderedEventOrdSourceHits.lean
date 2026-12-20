import Uniform2754HighSourceOrderedEventOrdSourceParent
import Uniform2754HighSourceOrderedEventOrdSourceAlias

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def targetDelta (arrive : Bool) (bit : ℕ) :=
  if arrive then 1024+bit else 1025-bit

def allowed (tc G g x n : ℕ) (arrive : Bool) : Prop :=
  let hits := possible x n (lowParent tc G g) (highParent tc G g)
  if g < G then hits (targetDelta arrive (knownBit tc G g))
  else hits 1024 ∨ hits 1025

theorem allowed_of_hit {tc G g v x n i : ℕ} (hc : Compatible tc G g v)
    (arrive : Bool) (hi : i < n)
    (he : x*n+i ≡ v/2 + targetDelta arrive (v%2) [MOD 2049]) :
    allowed tc G g x n arrive := by
  obtain ⟨hl,hu⟩ := parent_range hc
  have h := alias_possible hl hu hi he
  unfold allowed
  dsimp only
  split
  next hg =>
    rw [←known_bit hg hc]
    exact h
  have ht : targetDelta arrive (v%2) = 1024 ∨ targetDelta arrive (v%2) = 1025 := by
    unfold targetDelta
    split <;> omega
  rcases ht with ht|ht
  · exact Or.inl (ht ▸ h)
  exact Or.inr (ht ▸ h)

def hits (v x n : ℕ) (arrive : Bool) :=
  (range n).filter (fun i => x*n+i ≡ v/2 + targetDelta arrive (v%2) [MOD 2049])

theorem hits_le {tc G g v : ℕ} (hc : Compatible tc G g v)
    (x n : ℕ) (hn : n ≤ 2049) (arrive : Bool) :
    (hits v x n arrive).card ≤ if allowed tc G g x n arrive then 1 else 0 := by
  split
  · apply card_le_one.mpr
    intro i hi j hj
    simp only [hits,mem_filter,mem_range] at hi hj
    exact alias_unique hn hi.1 hj.1 hi.2 hj.2
  next h =>
    apply le_of_eq
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro i hi
    simp only [hits,mem_filter,mem_range] at hi
    exact h (allowed_of_hit hc arrive hi.1 hi.2)

#print axioms hits_le
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

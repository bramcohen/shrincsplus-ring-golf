import Uniform2754HighSourceOrderedEventOrdSourceResidue
import Uniform2754HighSourceOrderedEventOrdSourceHitWeight

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem hit_location {i x y w l : ℕ} (hw : w < l)
    (h : i+y ≡ x+w [MOD 2049]) :
    covers (residue x y) l i ∧
      (i ∈ endpoints (residue x y) l → w = 0 ∨ w+1 = l) := by
  have he := residue_spec x y
  have hz : residue x y < 2049 := Nat.mod_lt _ (by decide)
  unfold Nat.ModEq at h he
  constructor
  · unfold covers
    omega
  intro hi
  unfold endpoints at hi
  split at hi
  · simp at hi
  rw [mem_insert,mem_singleton] at hi
  omega

theorem hit_charge {i x y w d : ℕ} (hw : w ≤ 2^d)
    (h : i+y ≡ x+w [MOD 2049]) {v : ℚ} (hn : 0 ≤ v) (hu : v ≤ 1) :
    v^(if w = 0 ∨ w = 2^d then d+1 else d) ≤
      hitWeight (residue x y) (2^d+1) i v d := by
  obtain ⟨hc,he⟩ := hit_location (Nat.lt_succ_of_le hw) h
  unfold hitWeight
  rw [if_pos hc]
  by_cases hi : i ∈ endpoints (residue x y) (2^d+1)
  · rw [if_pos hi,if_pos (show w = 0 ∨ w = 2^d by simpa using he hi)]
  rw [if_neg hi]
  split
  · rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hu
  exact le_rfl

#print axioms hit_charge
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

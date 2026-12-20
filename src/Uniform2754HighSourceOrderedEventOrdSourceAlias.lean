import Uniform2754HighSourceOrderedEventOrdSourceResidue

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def possible (x n lo hi delta : ℕ) :=
  covers (residue (x*n) hi) (n+(hi-lo)) delta

theorem alias_possible {x n lo hi p i delta : ℕ}
    (hl : lo ≤ p) (hu : p ≤ hi) (hi' : i < n)
    (he : x*n+i ≡ p+delta [MOD 2049]) :
    possible x n lo hi delta := by
  have hr := residue_spec (x*n) hi
  unfold possible covers
  unfold Nat.ModEq at he hr
  have hz : residue (x*n) hi < 2049 := Nat.mod_lt _ (by decide)
  omega

theorem possible_iff {x n p delta : ℕ} :
    possible x n p p delta ↔ ∃ i < n, x*n+i ≡ p+delta [MOD 2049] := by
  refine ⟨?_,fun ⟨_,hi,he⟩ => alias_possible le_rfl le_rfl hi he⟩
  intro h
  unfold possible covers at h
  rw [Nat.sub_self,Nat.add_zero] at h
  refine ⟨_,h,?_⟩
  have hr := residue_spec (x*n) p
  have hz : residue (x*n) p < 2049 := Nat.mod_lt _ (by decide)
  unfold Nat.ModEq at hr ⊢
  omega

theorem alias_unique {x n p delta i j : ℕ} (hn : n ≤ 2049) (hi : i < n) (hj : j < n)
    (he : x*n+i ≡ p+delta [MOD 2049]) (hf : x*n+j ≡ p+delta [MOD 2049]) :
    i = j := by
  have hh := Nat.ModEq.add_left_cancel' (x*n) (he.trans hf.symm)
  unfold Nat.ModEq at hh
  rwa [Nat.mod_eq_of_lt (hi.trans_le hn),Nat.mod_eq_of_lt (hj.trans_le hn)] at hh

#print axioms possible_iff
#print axioms alias_unique
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

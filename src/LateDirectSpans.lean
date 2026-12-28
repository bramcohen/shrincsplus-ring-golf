import Uniform2754ChainPrefixProofSliced
import Alias29FastCDF

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Mass
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable {t : Quad} {c : ℕ}

theorem span_le (ht : ∀ i, t i ≤ cap 8+1) (i j : ℕ) :
    spanCount 8 t i j ≤ 2025 := by
  have hv : ∀ z, Paired.selected 8 t i j z ≤ cap 8+1 := by
    intro z
    unfold Paired.selected
    split
    · exact ht _
    exact le_rfl
  rw [spanCount, cnt_eq 8 _ hv, exactCount 8 _ hv, Contacts.admitted]
  exact (card_filter_le _ _).trans (by rw [card_univ,Fintype.card_fin]; decide)

def bound (c i j : ℕ) :=
  if j = 4 then 2^i * 2025 * (2^(3-c)*1)
  else if j ≤ c then 2^(3-j+i)*2025 else 0

theorem exit_le (ht : ∀ i, t i ≤ cap 8+1) (c i j : ℕ) :
    cutSpan 8 c t i j ≤ if j ≤ c then 2^(3-j+i)*2025 else 0 := by
  unfold cutSpan
  split
  · unfold exitSpan
    split
    · exact Nat.mul_le_mul_left _ (span_le ht i j)
    exact Nat.zero_le _
  exact le_rfl

theorem center_le (ht : ∀ i, t i ≤ cap 8+1) (hc : c < 4) :
    cutCenter 8 c t 1 ≤ 32400 := by
  unfold cutCenter closeSpan
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (exit_le ht c 0 0) (exit_le ht c 0 1)) (exit_le ht c 0 2))
      (exit_le ht c 0 3)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (span_le ht 0 4)))) ?_
  interval_cases c <;> decide

theorem entries_le (ht : ∀ i, t i ≤ cap 8+1) (c i : ℕ) (L : List ℕ) :
    (L.map (fun j => if j=4 then closeSpan 8 t (2^(3-c)*1) i else cutSpan 8 c t i j)).sum ≤
      (L.map (bound c i)).sum := by
  induction L with
  | nil => exact le_rfl
  | cons j L ih =>
    simp only [List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    rw [bound]
    split
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (span_le ht i 4))
    exact exit_le ht c i j

theorem offer_le (ht : ∀ i, t i ≤ cap 8+1) (hc : c < 4) (i : Fin 4) :
    shortOff 8 c t 1 i ≤ 129600 := by
  have h : feeVisitor 8 t i ≤ 32400 := by unfold feeVisitor; split <;> decide
  have g : feeSender 8 false t i ≤ 64800 :=
    Nat.mul_le_mul_left 32 (span_le ht i.val (i.val+1))
  have size : ∀ a j : Fin 4, j.val ≤ a.val →
      ((after j).map (bound a.val (j.val+1))).sum ≤ 32400 := by decide +kernel
  rw [shortOff]
  split
  · next ha =>
    exact (Nat.add_le_add h (Nat.add_le_add g ((entries_le ht c (i.val+1) (after i)).trans
      (size ⟨c,hc⟩ i ha)))).trans (by decide)
  exact Nat.zero_le _

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Mass

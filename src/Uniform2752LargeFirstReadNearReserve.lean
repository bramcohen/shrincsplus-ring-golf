import Uniform2752LargeFirstReadTransportSpec
import Uniform2752LargeFirstReadBasicLimit

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board

def validDates {N : Type} (date : N → ℕ) (b : Bool) (j : ℕ) :=
  ∀ n, j+1 ≤ date n ∧ date n ≤ j + (if b then 2 else 6)

theorem near_nn (b : Bool) (j : ℕ) (g : Bool) (s : ℕ) : 0 ≤ nearReserve b j g s := by
  unfold nearReserve
  split_ifs <;> norm_num

theorem immediate_limit {b : Bool} {j d : ℕ} (lo : j+1 ≤ d)
    (hi : d ≤ j + (if b then 2 else 6)) (g : Bool) (s : ℕ) :
    Reads.immediate s d g ≤ nearReserve b j g s := by
  unfold Reads.immediate
  split
  · rename_i eq
    unfold nearReserve
    rw [if_pos (by cases b <;> simp_all <;> omega :
      j+12 ≤ s ∧ s ≤ j + (if b then 13 else 17))]
    exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
  split
  · rename_i eq
    unfold nearReserve
    rw [if_pos (show g ∧ j+11 ≤ s ∧ s ≤ j + (if b then 12 else 16) from
      ⟨eq.1,by cases b <;> simp_all <;> omega⟩)]
    exact le_add_of_nonneg_left (by split_ifs <;> norm_num)
  exact near_nn ..

theorem initial_limit {N : Type} [Fintype N] [Subsingleton N] {date : N → ℕ}
    {b : Bool} {j : ℕ} (ok : validDates date b j) (e : ℕ) (v : Interval) (g : Bool) :
    initialCost 1 29 e date v g ≤
      Retained.Local.basicPrice 32 29 v.start + (Retained.Local.exitPrice 32 e v.start g : ℚ) +
        nearReserve b j g v.start := by
  unfold initialCost
  change Retained.Local.basicPrice 32 29 v.start + (Retained.Local.exitPrice 32 e v.start g : ℚ) +
    (∑ n, Reads.immediate v.start (date n) g) ≤ _
  apply add_le_add_right
  cases isEmpty_or_nonempty N with
  | inl empty =>
    rw [Fintype.sum_empty]
    exact near_nn ..
  | inr nonempty =>
    obtain ⟨n⟩ := nonempty
    rw [sum_eq_single n (fun m _ ne => (ne (Subsingleton.elim m n)).elim)
      (fun h => (h (mem_univ _)).elim)]
    exact immediate_limit (ok n).1 (ok n).2 g v.start

#print axioms near_nn
#print axioms immediate_limit
#print axioms initial_limit
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

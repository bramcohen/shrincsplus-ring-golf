import Uniform2752LargeFirstReadPaidFlag

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

/-- Rows used by the directional sum, with pre-first dates always retained. -/
def included (j n f s : ℕ) :=
  s ≤ 35 ∧ (j < s → s/4 < n → n - s/4 ≤ 3 → f / 2^(n - s/4 - 1) % 2 = 1)

theorem included_all (j n s : ℕ) (hi : s ≤ 35) : included j n 7 s := by
  refine ⟨hi,fun _ lt le => ?_⟩
  rcases show n-s/4-1 = 0 ∨ n-s/4-1 = 1 ∨ n-s/4-1 = 2 by omega with h|h|h <;>
    rw [h] <;> decide

theorem included_arrival {j s : ℕ} {M : Fin 11 → Miss} {t : Timeline} {c : Change}
    (ok : passing j t M) (hs : s ∈ paidDates j M c) (hi : s ≤ 35) (z : Fin 11) :
    included j z.val (2*((t.state z.castSucc).2.val/2)+1) s := by
  refine ⟨hi,fun lo lt le => ?_⟩
  have bit := flag_window ok hs lo hi z.val (by omega) lt le
  have eq : entryFlag t z.val = (t.state z.castSucc).2.val :=
    congrArg (fun i => (t.state i).2.val) (Fin.ext (Nat.mod_eq_of_lt (by omega)))
  rw [eq] at bit
  rcases show z.val-s/4-1 = 0 ∨ z.val-s/4-1 = 1 ∨ z.val-s/4-1 = 2 by omega with h|h|h <;>
    rw [h] at bit ⊢ <;> norm_num at bit ⊢ <;> omega

theorem included_guard {j s : ℕ} {M : Fin 11 → Miss} {t : Timeline} {c : Change}
    (ok : passing j t M) (hs : s ∈ paidDates j M c) (hi : s ≤ 35) :
    included j 11 (if 4 ≤ (t.state (Fin.last 11)).2.val then 7 else 3) s := by
  split
  · exact included_all _ _ _ hi
  rename_i small
  refine ⟨hi,fun lo lt le => ?_⟩
  have bit := flag_window ok hs lo hi 11 le_rfl lt le
  have eq : entryFlag t 11 = (t.state (Fin.last 11)).2.val := rfl
  rw [eq,show 11-s/4-1=2 by omega] at bit
  norm_num at bit
  omega

#print axioms included_arrival
#print axioms included_guard
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

import Uniform2752LargeSweepCompare

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

/-- The selected-site calculation may enumerate sorted weight multisets.
An equal weight at two positions is still counted twice. -/
theorem mixed_perm (r : ℚ) (F : ℚ → ℚ) {u v : List ℚ} (h : u.Perm v) (z : ℚ) :
    mixed r F u z = mixed r F v z := by
  induction h generalizing z with
  | nil => rfl
  | cons w _ ih => simp only [mixed,ih]
  | swap a b l =>
    simp only [mixed]
    rw [add_right_comm z (2048*b) (2048*a)]
    ring
  | trans _ _ ih1 ih2 => exact (ih1 z).trans (ih2 z)

theorem weighted_perm (r : ℚ) (F : ℚ → ℚ) {u v : List ℚ} (h : u.Perm v) (z : ℚ) :
    weighted r F u z = weighted r F v z := by
  induction h generalizing z with
  | nil => rfl
  | cons w _ ih => simp only [weighted,ih]
  | swap a b l =>
    simp only [weighted]
    rw [add_right_comm z (2048*b) (2048*a)]
    ring
  | trans _ _ ih1 ih2 => exact (ih1 z).trans (ih2 z)

theorem chosen_perm (r : ℚ) (z : ℚ) (k : ℕ) {ws ws' sites sites' : List ℚ}
    (hw : ws.Perm ws') (hs : sites.Perm sites') :
    chosen r (ordinary r ws z) sites k = chosen r (ordinary r ws' z) sites' k := by
  have eq (a : ℚ) : ordinary r ws a k = ordinary r ws' a k :=
    weighted_perm r _ hw a
  have applyDiff (l u : List ℚ) : chosen r (ordinary r l z) u k =
      mixed r (fun t => ordinary r l t k) u.reverse z := by
    simpa only [List.reverse_reverse] using chosen_ordinary r l u.reverse z k
  rw [applyDiff,applyDiff,show (fun t => ordinary r ws t k) =
    (fun t => ordinary r ws' t k) from funext eq]
  exact mixed_perm r _ ((List.reverse_perm sites).trans (hs.trans (List.reverse_perm sites').symm)) z

theorem ordinary_cons (r w : ℚ) (ws : List ℚ) (z : ℚ) (k : ℕ) :
    ordinary r (w :: ws) z k =
      ordinary r ws z k + incr r w (ordinary r ws z) k := by
  rw [incr_ordinary]
  simp only [ordinary,weighted]
  ring

#print axioms chosen_perm
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor

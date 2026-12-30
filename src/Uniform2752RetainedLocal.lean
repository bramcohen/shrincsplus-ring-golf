import Uniform2752InteriorBandOwnerFiber
import Uniform2752InteriorBandReleaseCount
import Uniform2752RetainedContact

/-! RetainedContact2752 §4. A last record is either fresh or
released at a known site. A nonhead uses the basic component plus
exit excesses. A prescribed marker head uses its last record only. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Local
open Finset Contacts Labels
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

def basicPrice (u q s : ℕ) :=
  max (q : ℚ) ((q : ℚ) * 2048 * Fresh.hits u (2^s) / (((u-1)*2^s : ℕ) : ℚ))

def fresh (u w s z : ℕ) :=
  2048 * ((Fresh.ownerPairs u w (2^s) z).card : ℚ) / (((u-1)*2^s : ℕ) : ℚ)

theorem fresh_le {u w q z : ℕ} (hw : w < u) (hz : z < 2049) (hq : 0 < q) (s : ℕ) :
    fresh u w s z ≤ basicPrice u q s / q := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_max_right _ _)
  unfold fresh
  rw [div_mul_eq_mul_div,mul_comm _ (q:ℚ),← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Fresh.owner_count hw hz _)) (by positivity)) (by positivity)

def delta (a d z : ℕ) : ℚ :=
  if d ≤ 10 ∧ (Fresh.fiber a (2^d) z).Nonempty then 2^(11-d)-1 else 0

theorem delta_nn (a d z : ℕ) : 0 ≤ delta a d z := by
  unfold delta
  split
  · exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  · exact le_rfl

theorem released (a d z : ℕ) : Fresh.released a d z ≤ 1 + delta a d z := by
  unfold delta
  split
  · rename_i h
    rw [add_comm,sub_add_cancel]
    exact Fresh.short_lag _ _ _ h.1
  · rename_i h
    rw [add_zero]
    by_cases l : d ≤ 10
    · have e := not_nonempty_iff_eq_empty.mp (fun hn => h ⟨l,hn⟩)
      simp [Fresh.released,e]
    · exact Fresh.long_lag _ _ _ (by omega)

theorem release_basic (a d z q u s : ℕ) (pos : 0 < q) :
    Fresh.released a d z - delta a d z ≤ basicPrice u q s / q := by
  refine (sub_le_iff_le_add.mpr (released a d z)).trans ?_
  rw [le_div_iff₀ (by positivity : (0:ℚ) < q),one_mul]
  exact le_max_left _ _

def exitPrice (u e s : ℕ) (guard : Bool) :=
  if guard then 3*e else if 11 ≤ s then e + if u = 16 ∧ s ≤ 14 then 2 else 0 else 0

def activeExit (s t : ℕ) (guard : Bool) : Prop :=
  s = t+11 ∨ guard = true ∧ s = t+10

theorem common_block {s t : ℕ} {g : Bool} (hs : s ≤ 45) (hg : g = true → s = 44)
    (h : activeExit s t g) : 11 ≤ s ∧ t/4 = (s-11)/4 ∧ t/4 ≤ 8 := by
  rcases h with h|⟨a,b⟩
  · omega
  · have := hg a
    omega

variable {L : Type}

theorem exit_sum {u e s z : ℕ} {g : Bool} (hs : s ≤ 45) (hg : g = true → s = 44)
    (E : Finset L) (turn start : L → ℕ) (active : ∀ x ∈ E, activeExit s (turn x) g)
    (limit : ∀ b ≤ 8, (∀ x ∈ E, turn x / 4 = b) →
      E.card ≤ e + if u = 16 ∧ b = 0 then 2 else 0) :
    ∑ x ∈ E, delta (start x) (s-(turn x+1)) z ≤ (exitPrice u e s g : ℚ) := by
  by_cases h : E.Nonempty
  · obtain ⟨x,hx⟩ := h
    have p := common_block hs hg (active x hx)
    have r := limit ((s-11)/4) (by omega)
      (fun y hy => (common_block hs hg (active y hy)).2.1)
    have cap : ∀ y ∈ E, delta (start y) (s-(turn y+1)) z ≤
        (if g then (3:ℚ) else 1) := by
      intro y hy
      unfold delta
      split
      · rcases active y hy with h|⟨a,h⟩
        · rw [show s-(turn y+1) = 10 by omega]
          cases g <;> norm_num
        · rw [show s-(turn y+1) = 9 by omega,a]
          norm_num
      · split <;> norm_num
    refine (sum_le_sum cap).trans ?_
    rw [sum_const,nsmul_eq_mul]
    cases g
    · simp only [Bool.false_eq_true,if_false,mul_one,exitPrice,if_pos p.1]
      exact_mod_cast (by split_ifs at * <;> omega :
        E.card ≤ e + if u = 16 ∧ s ≤ 14 then 2 else 0)
    · have se := hg rfl
      have le : E.card ≤ e := by split at r <;> omega
      simp only [exitPrice,if_true,Nat.cast_mul,Nat.cast_ofNat]
      linarith [show (E.card : ℚ) ≤ e from Nat.cast_le.mpr le]
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    positivity

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Local

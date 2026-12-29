import Uniform2752InteriorBandSiteBill
import Uniform2752InteriorBandPartition

/-! Only one block can supply a short exit to a given date.
The two guard lags use the same block and its labels only once. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open Finset Uniform2752InteriorBandRates
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands (adjusted_le)
set_option autoImplicit false

def exitsAt (s t : ℕ) (z : Bool) : Prop :=
  s = t+11 ∨ (z = true ∧ s = t+10)

def exitBlock (s : ℕ) : Fin 9 := ⟨min 8 ((s-11)/4),by omega⟩

theorem same_block {s t : ℕ} {z : Bool} (hs : s ≤ 45) (guard : z = true → s = 44)
    (h : exitsAt s t z) : 11 ≤ s ∧ t / 4 = (exitBlock s).val := by
  unfold exitBlock
  rcases h with e|⟨g,e⟩
  · dsimp; omega
  have := guard g
  dsimp; omega

variable {Λ : Type} [Fintype Λ]

theorem exit_allowance (I : Inputs) (k : Fin 3) (width : I.u = 16 ↔ k = 0)
    (E : Fin 9 → Finset Λ)
    (limit : Reentry.InteriorFold.Bands.adjusted k (fun b => (E b).card) ≤ I.e)
    (s : ℕ) (z : Bool) (hs : s ≤ 45) (guard : z = true → s = 44)
    (a : Λ → ℚ) (nz : ∀ l, a l ≠ 0 →
      ∃ t, exitsAt s t z ∧ ∀ b : Fin 9, t / 4 = b.val → l ∈ E b)
    (cap : ∀ l, a l ≤ if z then 3 else 1) :
    ∑ l, a l ≤ (extra I s z : ℚ) := by
  have m := adjusted_le.mp limit (exitBlock s)
  change (E (exitBlock s)).card ≤ _ at m
  have active (l : Λ) (h : a l ≠ 0) : 11 ≤ s ∧ l ∈ E (exitBlock s) := by
    obtain ⟨t,p,mem⟩ := nz l h
    obtain ⟨lo,eq⟩ := same_block hs guard p
    exact ⟨lo,mem _ eq⟩
  by_cases lo : 11 ≤ s
  · rw [← sum_subset (subset_univ (E (exitBlock s))) (fun l _ out =>
      Classical.byContradiction fun h => out (active l h).2)]
    refine (sum_le_sum fun i _ => cap i).trans ?_
    rw [sum_const,nsmul_eq_mul]
    unfold Reentry.InteriorFold.Bands.extra at m
    have eq : exitBlock s = 0 ↔ s ≤ 14 := by
      rw [Fin.ext_iff]
      change min 8 ((s-11)/4) = 0 ↔ _
      omega
    simp only [eq,← width] at m
    unfold extra
    cases z
    · simp only [Bool.false_eq_true,if_false,mul_one,if_pos lo,add_zero]
      simp only [lo,true_and,and_comm (a := s ≤ 14)]
      exact_mod_cast m
    have e := guard rfl
    subst s
    norm_num at m
    have le : (E (exitBlock 44)).card * 3 ≤ I.e + 2 * I.e := by omega
    simp only [if_true,if_pos (show 44 ≥ (11:ℕ) by decide),
      if_neg (show ¬(11 ≤ (44:ℕ) ∧ 44 ≤ 14 ∧ I.u = 16) by omega),add_zero]
    exact_mod_cast le
  rw [sum_eq_zero (fun l _ => Classical.byContradiction fun h => lo (active l h).1)]
  positivity

#print axioms exit_allowance
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh

import Uniform2754HighSourceOrderedEventOrdForestLeg
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestJoint
open Finset ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {q : ℚ} {r F a b : ℕ → ℚ} {roots : ℕ → Finset Site} {P : Finset Pin}
  {H N : ℕ}
local notation "S" => table q r F roots a b H
local notation "K" => childProd q r F S
local notation "e" => bearing q r F roots b S

variable {L : Label}
local notation "β" => (fun (s : ℕ) (y : Site) => (bumpS (b s) (roots s) y : ℝ))

theorem bond_nonneg (hb : ∀ t, 0 ≤ b t) (t : ℕ) (x : Site) (A P : Finset Pin) :
    0 ≤ bond b P t x A := by
  unfold bond
  split
  · exact Rat.cast_nonneg.mpr (pow_nonneg (add_nonneg zero_le_one (hb _)) _)
  · exact zero_le_one

theorem Local.label_le (hL : Local roots b P e L N)
    (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (end0 : roots H = ∅) (hN : N ≤ H) (m t : ℕ) (ht : t+m = N)
    (x : Site) (A : Finset Pin) (hne : A ≠ ∅) :
    (Srec2 q r F roots a b P m A t x : ℝ) ≤ β t x * K t x * L t x A := by
  induction m generalizing t x A with
  | zero =>
    simp only [Srec2,if_neg hne,Rat.cast_zero]
    exact mul_nonneg (mul_nonneg (by exact_mod_cast bumpS_nonneg (hb t) (roots t) x)
      (zero_le_one.trans (child_one hr ha hb _ _))) (hL.nonneg _ _ _)
  | succ m ih =>
    have hb0 : 0 ≤ (bumpS (b t) (roots t) x : ℝ) := by
      exact_mod_cast bumpS_nonneg (hb t) (roots t) x
    have hk := mul_nonneg hb0 (zero_le_one.trans (child_one (roots:=roots) (H:=H) hr ha hb t x))
    have hv := mul_nonneg hk (hL.nonneg t x A)
    by_cases hx : x ∈ roots t
    · simpa only [Srec2,if_pos hx,if_neg hne,Rat.cast_zero] using hv
    by_cases hp : (t,x) ∈ P → (t,x) ∈ A
    case neg =>
      push Not at hp
      simpa only [Srec2,if_neg hx,if_neg hp.2,if_pos hp.1,Rat.cast_zero] using hv
    have hstep := hL.step t (by omega) x hx A hne hp
    let G := (Fintype.piFinset fun _ : Site => (A.erase (t,x)).powerset).filter
      (Splits x (A.erase (t,x)))
    let f := fun g => kidFac2 q r F (roots t) P
      (fun A' s y => Srec2 q r F roots a b P m A' s y) t x g
    have hsum : ((∑ g ∈ G, f g : ℚ) : ℝ) ≤ K t x * cost roots P e L t x (A.erase (t,x)) := by
      rw [Rat.cast_sum,cost,mul_sum]
      exact sum_le_sum fun g _ =>
        children_le hr ha hb end0 P (m:=m) (t:=t) (by omega) (ih (t+1) (by omega)) x g
    have he : (Srec2 q r F roots a b P (m+1) A t x : ℝ) =
        bond b P t x A * β t x * ((∑ g ∈ G, f g : ℚ) : ℝ) := by
      dsimp only [G,f]
      rw [Srec2,if_neg hx,bond]
      by_cases ho : (t,x) ∈ A
      · rw [if_pos ho,if_pos ho,Rat.cast_mul,Rat.cast_mul]
      have hn : (t,x) ∉ P := mt hp ho
      rw [if_neg ho,if_neg hn,if_neg ho,erase_eq_of_notMem ho,one_mul]
      by_cases hy : rootPartner (roots t) x
      · rw [if_pos hy,Rat.cast_mul]
        simp only [bumpS,if_pos (show sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x from hy)]
      · rw [if_neg hy,if_neg hne]
        unfold rootPartner at hy
        simp [bumpS,hy]
    rw [he]
    refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg (bond_nonneg hb _ _ _ _) hb0)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hstep hk)

#print axioms Local.label_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestJoint

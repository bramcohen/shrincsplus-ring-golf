import TrioWindowMarked
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
variable {q : ℕ} (D : Finset (Fin q))
def mix (B Y : Fin q → Path) (j : Fin q) := if j ∈ D then B j else Y j
theorem mixed (B Y : Fin q → Path) : marked D (mix D B Y) ↔ marked D B := by
  apply exists_congr
  intro g
  apply exists_congr
  intro j
  constructor <;> intro h k hk <;>
    apply mem_filter.mpr <;> refine ⟨mem_univ _,?_⟩ <;>
    simpa only [mix,if_pos hk] using (mem_filter.mp (h hk)).2

theorem freshAverage (f : (Fin q → Path) → ℚ) :
    umean (Fin q → Path) f =
      umean (Fin q → Path) (fun B => umean (Fin q → Path) (fun Y => f (mix D B Y))) := by
  let swap (z : (Fin q → Path) × (Fin q → Path)) := (mix D z.1 z.2,mix D z.2 z.1)
  have inv : Function.Involutive swap := by
    rintro ⟨B,Y⟩
    apply Prod.ext <;> funext j <;> by_cases hj : j ∈ D <;> simp [swap,mix,hj]
  have h := umean_equiv (show (Fin q → Path) × (Fin q → Path) ≃ (Fin q → Path) × (Fin q → Path)
    from ⟨swap,swap,inv,inv⟩) (fun z => f z.1)
  rw [umean_prod_fst,umean_prod] at h
  exact h.symm

theorem localized (hD : D.card=4) (f : (Fin q → Path) → ℚ)
    (hf : ∀ B, marked D B → umean (Fin q → Path) (fun Y => f (mix D B Y)) ≤ squareCeiling q) :
    umean (Fin q → Path) (fun B => if marked D B then f B else 0) ≤
      680*2049^3/2048^12*squareCeiling q := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (markRate D hD) (Nat.cast_nonneg _))
  rw [freshAverage D,←umean_mul_right]
  apply umean_mono
  intro B
  by_cases h : marked D B
  · simpa only [mixed,h,if_true,one_mul] using hf B h
  simp only [mixed,h,if_false,umean_const,zero_mul,le_refl]

variable (i : Fin 31)
def productSquare (B : Helpers i) (R : Matrix (load i)) :=
    (((earlyKeys i B R).card * middleWidth i B R * (lateKeys i B R).card : ℕ):ℚ)^2
def freshGoal := ∀ D : Finset (Fin (load i)), D.card=4 → ∀ B, marked D B →
  umean (Helpers i) (fun Y => umean (Matrix (load i)) (productSquare i (mix D B Y))) ≤ squareCeiling (load i)
theorem estimateFresh (h : freshGoal i) : jointEstimate i := by
  let T : Finset (Finset (Fin (load i))) := univ.powersetCard 4
  let f (B : Helpers i) := umean (Matrix (load i)) (productSquare i B)
  let g (D) (B : Helpers i) := if marked D B then f B else 0
  have nn (B : Helpers i) (D) (_ : D ∈ T) : 0 ≤ g D B := by
    unfold g
    split
    · exact umean_nonneg fun _ => sq_nonneg _
    exact le_rfl
  have each (B : Helpers i) : umean (Matrix (load i)) (jointMass i B) ≤ ∑ D ∈ T, g D B := by
    change umean (Matrix (load i)) (fun R => jointMass i B R) ≤ _
    by_cases hp : relay 4 0 B
    · obtain ⟨k,hk,j,hj⟩ := hp
      obtain ⟨S,hs,he⟩ := exists_subset_card_eq hj
      have mem : S ∈ T := mem_powersetCard.mpr ⟨subset_univ _,he⟩
      apply le_trans _ (single_le_sum (nn B) mem)
      have hm : marked S B := ⟨⟨k,hk.1⟩,j,hs⟩
      unfold g
      rw [if_pos hm]
      have hp : relay 4 0 B := ⟨k,hk,j,hj⟩
      apply umean_mono
      intro R
      simp only [jointMass,if_pos hp,productSquare,le_refl]
    simp only [jointMass,if_neg hp,umean_const]
    exact sum_nonneg (nn B)
  unfold jointEstimate
  apply (umean_mono each).trans
  rw [umean_sum]
  apply (sum_le_sum fun D hD => localized D (mem_powersetCard.mp hD).2 f
    (h D (mem_powersetCard.mp hD).2)).trans
  rw [sum_const,nsmul_eq_mul,show T.card=(load i).choose 4 by simp [T],jointCount]
  exact le_of_eq (by ring)
#print axioms estimateFresh
end Window
end
end Short2755.Primary.TrioCross

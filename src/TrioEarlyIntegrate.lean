import TrioEarlyBill
import TrioEarlyNums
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
namespace Early
attribute [local irreducible] shadows
variable {q : ℕ} (D : Finset (Fin q)) (p : Fin q → ℕ) (c : Fin q)
    (b : Bool) (x : Batch q)
theorem startStats (hD : D.card=4) (s : ℕ) : within
    (fun a => W D p c a s) (input q (rand D c)) := by
  have a := poolStats (leftFits (free D c) (fun j => p j/2048) s) (self D c)
    (by unfold self; split <;> norm_num)
  rw [(freeSize D c hD).2,(freeSize D c hD).1] at a
  have eq : self D c=if rand D c then (1:ℚ) else 0 := by by_cases h : c∈D <;> simp [self,rand,h]
  simp only [W,poolSize,input,←eq]
  exact a
theorem endStats (hD : D.card=4) (j) : within
    (fun t => rhs D p c b x t j) (output q (rand D c) b) := by
  have a := poolStats (rightFits (free D c) (seeds D p c x) (y D p c b x j)) (reserve D c b)
    (by unfold reserve; split_ifs <;> norm_num)
  rw [(freeSize D c hD).2,(freeSize D c hD).1] at a
  have eq : reserve D c b=if rand D c && b then (2:ℚ) else 0 := by
    by_cases h : c∈D <;> simp [reserve,rand,h]
  unfold output
  rw [←eq]
  exact a
theorem lBounds (hD : D.card=4) (s : ℕ) : 0 ≤ L D p s ∧ L D p s ≤ 4 := by
  have hc : (fixedStarts D p s).card ≤ 4 := (card_le_card (filter_subset _ _)).trans hD.le
  exact ⟨Nat.cast_nonneg _,by unfold L; exact_mod_cast hc⟩
theorem yBounds (hD : D.card=4) (s : ℕ) : 0 ≤ Y D p s ∧ Y D p s ≤ 8 := by
  have hc : (fixedEnds D p s).card ≤ 4 := (card_le_card (filter_subset _ _)).trans hD.le
  unfold Y
  exact ⟨by positivity,by exact_mod_cast Nat.mul_le_mul_left 2 hc⟩
theorem sumEnd (hD : D.card=4) (hp : ∀ j, p j<4194304) :
    umean (Batch q) (fun t => ((mids D p c b x t).card:ℚ)^2) ≤
      conditional (output q (rand D c) b) (W D p c x (z p c b))
        (L D p (z p c b)) (Y D p (z p c b)) := by
  let s := z p c b
  let J := starts D p c x s
  have h := within.total (S:=J) (g:=fun j t => rhs D p c b x t j) (fun j _ => endStats D p c b x hD j)
  have hl := h.add (W D p c x s * Y D p s)
    (mul_nonneg (Nat.cast_nonneg _) (yBounds D p hD _).1)
  apply (umean_mono (fun t => pow_le_pow_left₀ (Nat.cast_nonneg _)
    (billRows D p c b x t hp) 2)).trans
  have eq : (J.card:ℚ)=L D p s+W D p c x s := by
    unfold J L W
    rw [startSize,Nat.cast_add]
  have g := hl.2.2
  simp only [eq] at g
  exact g
theorem sumStart (hD : D.card=4) (hp : ∀ j, p j<4194304) :
    umean (Batch q) (fun a => umean (Batch q) (fun t => ((mids D p c b a t).card:ℚ)^2)) ≤
      major (output q (rand D c) b) (input q (rand D c)) (L D p (z p c b)) (Y D p (z p c b)) := by
  apply (umean_mono fun a => sumEnd D p c b a hD hp).trans
  exact averageFirst _ _ _ (startStats D p c hD _) (endStats D p c b (fun _ => 0) hD c).nn
    _ _ (lBounds D p hD _) (yBounds D p hD _)
#print axioms sumStart
end Early
end Window
end
end Short2755.Primary.TrioCross

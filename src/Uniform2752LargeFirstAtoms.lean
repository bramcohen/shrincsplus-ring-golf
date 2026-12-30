import Uniform2752LargeFirstSamples
import Uniform2752LargeFirstDirect

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Rank

abbrev Atoms (n : ℕ) (L : Law) (f : Option (Fin 4)) (i : FirstState) (m : Fin 15) :=
  Fin n × Samples n L.support f i.1.val (m.val-must f)

def fixedCost (L : Law) (f : Option (Fin 4)) (i : FirstState) (m : Fin 15) : ℚ :=
  let u := m.val-must f
  ((L.price i.2 - i.1.val).descFactorial u : ℚ) /
    (L.words * (16*L.words)^(i.1.val+m.val) : ℕ) / (4096^u * (u.factorial : ℚ))

def atom {n : ℕ} (ys : Fin n → Digits) (b : Fin 4 → Bool)
    (L : Law) (f : Option (Fin 4)) (i h : FirstState) (m : Fin 15) (p : Miss → ℚ)
    (x : Atoms n L f i m) : ℚ :=
  let y := evaluate ys (ys x.1) b L.support f x.2
  if L.feasible f i h m then fixedCost L f i m * (if y.2 = h.1.val then p y.1 else 0)
  else 0

theorem atom_nonneg {n : ℕ} (ys : Fin n → Digits) (b : Fin 4 → Bool)
    (L : Law) (f : Option (Fin 4)) (i h : FirstState) (m : Fin 15) (p : Miss → ℚ)
    (hp : ∀ D, 0 ≤ p D) (x : Atoms n L f i m) : 0 ≤ atom ys b L f i h m p x := by
  unfold atom
  dsimp only
  split
  · apply mul_nonneg
    · unfold fixedCost
      dsimp only
      positivity
    · split
      · exact hp _
      · exact le_rfl
  · exact le_rfl

theorem sum_atom {n : ℕ} (ys : Fin n → Digits) (b : Fin 4 → Bool)
    (L : Law) (f : Option (Fin 4)) (i h : FirstState) (m : Fin 15) (p : Miss → ℚ) :
    (∑ x, atom ys b L f i h m p x) = direct ys b L f i h m p := by
  by_cases ok : L.feasible f i h m
  · rw [Fintype.sum_prod_type]
    simp only [atom,direct,if_pos ok,← mul_sum]
    have eq (t : Fin n) := eval_eq ys ⟨ys t,1⟩ b L.support f i.1.val (m.val-must f)
      (fun D k => if k = h.1.val then p D else 0)
    simp only [← eq]
    unfold fixedCost
    dsimp only
    ring
  · simp [atom,direct,ok]

end Rank

#print axioms Rank.atom_nonneg
#print axioms Rank.sum_atom
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover

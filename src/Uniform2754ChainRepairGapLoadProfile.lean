import Uniform2754ChainRepairGapLoadCode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

structure Summary where
  pop : ℕ → ℕ
  badges : ℕ → ℕ

def summary (b : ℕ) (g : Fin n → Status) : Summary :=
  ⟨fun a => (atAge b g a).card,fun a => (star b g a).card⟩

def ink (u b E L : ℕ) (s : Summary) :=
  ∏ a∈range 5, colorFactor u b E L a 1 ^ (s.pop a-s.badges a) *
    colorFactor u b E L a 4 ^ s.badges a

def packed (u b n : ℕ) (s : Summary) (A : ℕ → ℕ → ℚ) :=
  let R := ink u b 1 1 s + 1
  Paired.row n R (ink u b R (R^(n+1)) s) (den u b) A

theorem ageBound (j : Fin n) (g : Fin n → Status) (b : ℕ) :
    ageAt b (g j)∈range 5 := by
  rw [mem_range]
  cases g j <;> simp only [ageAt] <;> omega

theorem paletteEq (h : Limit4 b g) (E L : ℕ) :
    (∏ j,(1+labelRate u b g j false * E + labelRate u b g j true * L)) =
      ink u b E L (summary b g) := by
  rw [←prod_fiberwise_of_maps_to (fun j _ => ageBound j g b :
    ∀ j∈univ,ageAt b (g j)∈range 5)]
  exact prod_congr rfl (fun a _ => hue (u:=u) h E L a)

theorem tabulate (hu : Width u) (hb : b < 11) (h : Limit4 b g)
    (A : ℕ → ℕ → ℚ) (pos : ∀ x y,0 ≤ A x y) :
    (∑ p : Pick (Fin n),weight g u b p * A (load p false) (load p true)) ≤
      packed u b n (summary b g) A := by
  unfold packed
  dsimp only
  let R := ink u b 1 1 (summary b g)+1
  have head : (∏ j,(1+labelRate u b g j false+labelRate u b g j true)) < R := by
    have eq := paletteEq (u:=u) h 1 1
    simp only [mul_one] at eq
    exact lt_of_eq_of_lt eq (Nat.lt_succ_self _)
  rw [←paletteEq (u:=u) h R (R^(n+1))]
  change _ ≤ Paired.row n R (code (labelRate u b g) n R) (den u b) A
  rw [rowEq n R (den u b) A (labelRate u b g) (Fintype.card_fin n).le head]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (pos ..)
  exact priceTicks _ _ (validUnit hu hb).1 _ _ _ (ticket hu hb h) p
#print axioms tabulate
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest

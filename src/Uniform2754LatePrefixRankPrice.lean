import Uniform2754LatePrefixRanks
import Uniform2754HighSourceConditional

/-! The joint rank probability, normalized by the full word space. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.RankMask
open Finset Contacts
open scoped Classical
noncomputable section

variable {T I W : Type} [DecidableEq T] [DecidableEq I] [Fintype I] [Fintype W]
variable (test : W → W → T → Prop) (mask : I → Finset T) (R E : Finset T)

/-- The helpers are independent conditional on the one shared target. -/
theorem atTarget (z : W) :
    probability (fun y : I → W => accepts (covered test mask z y) R E) =
      (score test mask R E z : ℚ) / (Fintype.card W : ℚ)^Fintype.card I := by
  rw [score_eq, probability, avg, Fintype.card_fun]
  simp only [Masks.ind, sum_boole, Int.cast_natCast, Nat.cast_pow]

/-- The normalized inclusion-exclusion step before averaging over the target. -/
theorem factors (z : W) :
    probability (fun y : I → W => accepts (covered test mask z y) R E) =
      ∑ D ∈ R.powerset, (-1 : ℚ)^D.card *
        ∏ i, ((below test z (mask i ∩ (D ∪ E))).card : ℚ) / Fintype.card W := by
  rw [atTarget, score, Int.cast_sum, sum_div]
  refine sum_congr rfl fun D _ => ?_
  rw [prod_div_distrib, prod_const, card_univ, ←mul_div_assoc]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_prod,
    Int.cast_natCast]

/-- Integer numerator with one term per target, including its multiplicity. -/
def price : ℚ :=
  ((∑ z, score test mask R E z : ℤ) : ℚ) /
    ((Fintype.card W : ℚ)^Fintype.card I * Fintype.card W)

theorem price_eq :
    price test mask R E =
      avg (fun z => probability (fun y : I → W => accepts (covered test mask z y) R E)) := by
  simp_rw [atTarget]
  rw [avg, ←sum_div, div_div, price, Int.cast_sum]

/-- One physical four-digit block with the same rank alphabet as the tickets. -/
def digitTest (b : ℕ) (z y : Fin (Paths.radix b)) (t : Fin 4) :=
  Paths.digitAt b z t.val ≤ Paths.digitAt b y t.val

theorem blockPrice (b : ℕ) (eligible : I → Finset (Fin 4)) (required forbidden : Finset (Fin 4)) :
    price (digitTest b) eligible required forbidden =
      avg (fun z => probability (fun y : I → Fin (Paths.radix b) =>
        accepts (fun t => ∃ i, t ∈ eligible i ∧
          Paths.digitAt b z t.val ≤ Paths.digitAt b (y i) t.val) required forbidden)) :=
  price_eq _ _ _ _

#print axioms factors
#print axioms blockPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.RankMask

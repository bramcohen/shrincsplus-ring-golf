import Alias29Lanes
import Alias29Radix
namespace Alias29.Convolve
open Finset Radix Short2755.Primary.RootGame.Alias29.Lanes
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
abbrev Kernel := Fin 12 → ℕ
abbrev Vector := ℕ → ℕ
abbrev Pair := Fin 12 × Fin 83
def knots (x : Fin 83) := min 65 (x.val-6)
def flipAt (j : Fin 12) := 11-j.val
def exponent (x : Pair) := flipAt x.1 + x.2.val
def product (a : Kernel) (v : Vector) (x : Pair) := a x.1 * v (knots x.2)
def reversed (R : ℕ) (a : Kernel) := pack R a flipAt
def padded (R : ℕ) (v : Vector) := pack R (fun x => v (knots x)) Fin.val
def dot (a : Kernel) (v : Vector) (spent r : ℕ) :=
  ∑ j : Fin 12, a j * v (nextLane r j.val spent)
variable (R : ℕ) (a : Kernel) (v : Vector)
theorem multiply : reversed R a * padded R v = pack R (product a v) exponent := by
  rw [reversed,padded,pack,pack,pack,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [product,exponent,pow_add]
  ring

theorem window (spent r : ℕ) (hs : spent ≤ 6) (hr : r ≤ 65) :
    atDegree (product a v) exponent (17+r-spent) = dot a v spent r := by
  rw [atDegree,sum_filter,Fintype.sum_prod_type,dot]
  apply sum_congr rfl
  intro j _
  let i : Fin 83 := ⟨6+r+j.val-spent,by omega⟩
  rw [sum_eq_single i]
  · have he : exponent (j,i) = 17+r-spent := by simp only [exponent,flipAt,i];omega
    rw [if_pos he]
    have hk : knots i = nextLane r j.val spent := by
      unfold knots nextLane
      simp only [i]
      omega
    simp only [product,hk]
  · intro z _ ne
    exact if_neg (by
      simp only [exponent,flipAt]
      have := mt Fin.ext ne
      simp only [i] at this
      omega)
  · simp

theorem mass :
    ∑ x, product a v x = (∑ j, a j) * ∑ i, v (knots i) := by
  rw [Fintype.sum_prod_type,sum_mul]
  exact sum_congr rfl fun _ _ => by rw [mul_sum]; rfl

theorem read (h : (∑ j, a j) * (∑ i, v (knots i)) < R)
    (spent r : ℕ) (hs : spent ≤ 6) (hr : r ≤ 65) :
    unpack R (reversed R a * padded R v) (17+r-spent) = dot a v spent r := by
  rw [multiply,recover _ _ _ 94 _ _ _ (by omega),window _ _ _ _ hs hr]
  · intro x
    simp only [exponent,flipAt];omega
  · rwa [mass]
#print axioms read
end Alias29.Convolve

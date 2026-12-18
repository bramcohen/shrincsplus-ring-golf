import Uniform2754OrdinaryHistoryProbeMiddle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Middle
variable {A B X Y H : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype H]
variable (U : X → H → ℚ) (V : Y → H → ℚ)
def outer (p : X × Y) := ∑ h,U p.1 h * V p.2 h
def linear (g : A → X → ℚ) (a : A) (h : H) :=
  ∑ x,g a x * U x h

omit [Fintype A] [Fintype B] in
theorem divide (f : A → X → ℚ) (g : B → Y → ℚ) (a : A) (b : B) :
    (∑ z : X × Y,(f a z.1 * g b z.2) * outer U V z) =
    ∑ h,linear U f a h * linear V g b h := by
  simp only [outer,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type,linear,linear,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

variable (w : A → ℚ) (v : B → ℚ) (f : A → X → ℚ) (g : B → Y → ℚ)
def price {n : ℕ} (z : Fin n → X × Y) :=
  ∑ a,∑ b,w a * v b * ∏ i,(f a (z i).1 * g b (z i).2)

theorem identity [DecidableEq H] (n : ℕ) :
    (∑ z : Fin n → X × Y,price w v f g z * ∏ i,outer U V (z i)) =
      combine w v (linear U f) (linear V g) n := by
  rw [←split]
  simp only [price,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have e := Fintype.prod_sum (fun (_ : Fin n) (z : X × Y) =>
    (f a z.1 * g b z.2) * outer U V z)
  rw [prod_const,card_univ,Fintype.card_fin] at e
  rw [←divide U V f g a b,e,mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [prod_mul_distrib,mul_assoc]

#print axioms identity
end Middle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

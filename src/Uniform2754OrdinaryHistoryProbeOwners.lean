import Uniform2754OrdinaryHistoryProbeCutBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Middle
variable {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H] {n : ℕ}

def pairUp (X Y : Type) (n : ℕ) : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) where
  toFun z := (fun i => (z i).1,fun i => (z i).2)
  invFun z := fun i => (z.1 i,z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def segment (U : X → H → ℚ) (f : (Fin n → X) → ℚ) (a : Fin n → H) :=
  ∑ x,f x * ∏ i,U (x i) (a i)
def joined (f : (Fin n → X) → ℚ) (g : (Fin n → Y) → ℚ) (z : Fin n → X × Y) :=
  f (fun i => (z i).1) * g (fun i => (z i).2)

variable (U : X → H → ℚ) (V : Y → H → ℚ) (f : (Fin n → X) → ℚ) (g : (Fin n → Y) → ℚ)
theorem separate :
    (∑ z,joined f g z * ∏ i,outer U V (z i)) =
    ∑ a : Fin n → H,segment U f a * segment V g a := by
  have e (z : Fin n → X × Y) :
      (∏ i,outer U V (z i)) = ∑ a : Fin n → H,∏ i,U (z i).1 (a i) * V (z i).2 (a i) :=
    Fintype.prod_sum (fun i h => U (z i).1 h * V (z i).2 h)
  simp_rw [e,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [←Equiv.sum_comp (pairUp X Y n).symm,Fintype.sum_prod_type,segment,segment,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [pairUp,Equiv.coe_fn_symm_mk,joined,prod_mul_distrib]
  ring

theorem cutAverage {k : Fin 3} {j : ℕ} {r : Ticket} (encode : Ticket → X × Y)
    (dom : ∀ p,freq encode p ≤ outer U V p)
    (pos : ∀ z,0 ≤ joined f g z)
    (ok : ∀ a : Bucket n,deepAt j k n a r → 1 ≤ joined f g (encode ∘ a)) :
    avg (fun a : Bucket n => Masks.ind (deepAt j k n a r)) ≤
    ∑ a : Fin n → H,segment U f a * segment V g a := by
  have e := disintegrate (fun (_ : Fin n) (_ : Ticket) => (1:ℚ)) encode (joined f g)
  simp only [prod_const_one,one_mul] at e
  rw [←separate]
  refine le_trans ?_ (le_trans e.le ?_)
  · apply avgMono
    intro a
    unfold Masks.ind
    split
    · exact ok a (by assumption)
    exact pos _
  apply sum_le_sum
  intro z _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun i _ => freqPos encode (z i)) (fun i _ => dom (z i))) (pos z)

#print axioms cutAverage
end Middle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

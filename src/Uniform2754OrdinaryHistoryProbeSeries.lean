import Uniform2754OrdinaryHistoryProbeOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Compare
variable {A B T E : Type} [Fintype A] [Fintype B] [Fintype E] {d n : ℕ}
variable (M : Machine A B T) (s : T)

def single (g : Trace A B d → ℚ) := ∑ x,g x * read M s x
theorem pure (g : Trace A B d → ℚ) (n : ℕ) :
    total M s (fun x : Data A B d n => ∏ i,g (x i)) = (single M s g) ^ n := by
  have e := Fintype.prod_sum (fun (_ : Fin n) (a : Trace A B d) => g a * read M s a)
  rw [prod_const,card_univ,Fintype.card_fin] at e
  rw [single,e,total]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib]
  rfl

def series (w : E → ℚ) (g : E → Trace A B d → ℚ) (x : Data A B d n) :=
  ∑ z,w z * ∏ i,g z (x i)

theorem seriesCost (w : E → ℚ) (g : E → Trace A B d → ℚ) (n : ℕ) :
    total M s (series (n:=n) w g) = ∑ z,w z * (single M s (g z)) ^ n := by
  simp_rw [←pure M s _ n]
  unfold total series
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

#print axioms seriesCost
end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

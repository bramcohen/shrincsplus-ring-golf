import Uniform2754ChainLateProofDpBoxSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp

def integral (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (g : Ticket → Bucket n → ℚ) :=
  avg (fun x => avg (fun y => if inside X Y x y then g x y else 0))

theorem integral_bound (U : Finset (Sample n j)) (inj : Set.InjOn (tickets (n:=n) (j:=j)) (↑U))
    (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (hit : ∀ d ∈ U, inside X Y d.1 d.2.1) (f : Sample n j → ℚ) (g : Ticket → Bucket n → ℚ)
    (nn : ∀ x y, 0 ≤ g x y) (le : ∀ d ∈ U, f d ≤ g d.1 d.2.1) :
    (∑ d ∈ U, f d * atomMass d) ≤ integral X Y g := by
  let W := fun w : Ticket × Bucket n =>
    (if inside X Y w.1 w.2 then g w.1 w.2 else 0) / Fintype.card (Bucket n) / Fintype.card Ticket
  calc
    _ ≤ ∑ w ∈ U.image tickets, W w := by
      rw [sum_image inj]
      apply sum_le_sum
      intro d hd
      refine le_trans (mul_le_mul_of_nonneg_right (le d hd) (atom_nn d)) ?_
      simp only [W,tickets,hit d hd,if_true,atomMass,←mul_div_assoc,mul_one,le_refl]
    _ ≤ ∑ w, W w := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro w _ _
      unfold W
      apply div_nonneg _ (by positivity)
      apply div_nonneg _ (by positivity)
      split
      · exact nn _ _
      · exact le_rfl
    _ = _ := by
      unfold integral avg W
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_div]

#print axioms integral_bound
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

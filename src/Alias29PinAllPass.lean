import Alias29PinAllBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
namespace Whole
variable (t : Whole H)
def succeeds (p : X → Path) (w : Path) (a : H → X × Column) (b : Column) :=
  Guard (fun j : ↥t.team => realize ((p (a j.val).1).site 44) (a j.val).2) (realize (w.site 44) b)
def winning (p : X → Path) (w : Path) (S : H → Finset X) (b : Column) :=
  (Fintype.piFinset (t.space p w S)).filter fun a => t.succeeds p w a b
theorem passBill (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j)) (v : t.fits g) :
    (∑ b, ((t.winning p w S b).card:ℚ)) ≤
      (∏ j, M j)*1020^(Fintype.card H+1)*t.bill u g := by
  have h (a : H → X × Column) :
      (∑ b : Column, if t.succeeds p w a b then (1:ℚ) else 0) =
      1020 * fraction (w.site 44) (observe t.team (fun _ => extractSite p) a) := by
    rw [fraction,Masks.pass,mul_sum]
    apply sum_congr rfl
    intro b _
    rw [←mul_assoc,PhysicalRanks.uniform,show (1020:ℚ)*(1/1020)=1 by norm_num,one_mul]
    rfl
  simp only [winning,←sum_boole]
  rw [sum_comm]
  simp_rw [h,←mul_sum]
  exact (mul_le_mul_of_nonneg_left (t.total hu hw old v) (by norm_num : (0:ℚ) ≤ 1020)).trans
    (le_of_eq (by rw [pow_succ];ring))
#print axioms passBill
end Whole
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial

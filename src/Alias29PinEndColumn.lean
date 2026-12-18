import Alias29PinEndBox
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
variable {X : Type} {p : X → Path} {S : Finset X} {M : ℚ} {w : Path}
    {u : ℕ} {key : X → Fin u} {g : Status}
def testBox (p : X → Path) (w : Path) (S : Finset X) (b : Column) :=
  (S ×ˢ (univ : Finset Column)).filter fun x =>
    GuardT (realize ((p x.1).site 44) x.2) (realize (w.site 44) b)
theorem testSum :
    (∑ b, ((testBox p w S b).card:ℚ)) = ∑ x ∈ S, (tBill ((p x).site 44) (w.site 44):ℚ) := by
  simp only [testBox,←sum_boole,sum_product]
  rw [sum_comm]
  simp only [tBill,terminalCharge,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
theorem testCenter (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w S 9 M g) {r : Run} (v : bandValid g r none) :
    (∑ b, ((testBox p w (pool p w S r) b).card:ℚ)) ≤
        M * ordinaryFee u g r * (4*34070) := by
  rw [testSum]
  have z : ((pool p w S r).card:ℚ) ≤ M*ordinaryFee u g r :=
    ordinaryCount hu hw old (filter_subset _ _) v.1 v.2.1 (fun _ hx => (mem_filter.mp hx).2)
  have q (x : X) : (tBill ((p x).site 44) (w.site 44):ℚ) ≤ 4*34070 := by
    exact_mod_cast PhysicalRanks.terminalRate ((p x).site 44) (w.site 44)
  refine (sum_le_sum (fun x _ => q x)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right z (by positivity)
#print axioms testCenter
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial

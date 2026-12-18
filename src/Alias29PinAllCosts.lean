import Alias29PinAllBill
import Alias29PinAllInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
namespace Whole
variable (t : Whole H)
def charge (u : ℕ) (g : H → Status) (j : H) :=
  if j ∈ t.team then oneFee u (g j) (t.run j) (t.live j)
  else bandCost u (g j) (t.run j) (t.marks j)
def faces := fun j : ↥t.team => t.live j.val
def mergedFee := merged (heads t.faces) (edges t.faces)
theorem splitPrice (u : ℕ) (g : H → Status) (j : H) :
    t.price u g j = t.charge u g j * if j ∈ t.team then volume (t.live j) else 1 := by
  unfold price charge
  split <;> simp
theorem merge (u : ℕ) (g : H → Status) (l : t.team.card ≤ 4) :
    t.bill u g = (∏ j, t.charge u g j)*t.mergedFee := by
  rw [bill]
  simp_rw [splitPrice]
  rw [prod_mul_distrib,mul_assoc,←prod_filter,filter_mem_eq_inter,univ_inter,
      prod_subtype t.team (fun _ => Iff.rfl)]
  exact congrArg (fun v => (∏ j, t.charge u g j)*v)
    (mergedJoint t.faces (by rw [Fintype.card_coe];exact l))
#print axioms merge
end Whole
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial

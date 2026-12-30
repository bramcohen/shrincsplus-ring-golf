import Alias29ContactsPairStatus
import Alias29ContactsPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
variable {X H : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
def combineBox (h : H) (B : H → Finset (X × Column)) (A : Column → Finset (X × Column))
    (b : Column) := Fintype.piFinset fun j => if j=h then A b else B j
theorem combineCount {h : H} {B : H → Finset (X × Column)} {A : Column → Finset (X × Column)}
    {a : ℚ} {f : H → ℚ} (one : (∑ b, ((A b).card:ℚ)) ≤ a)
    (more : ∀ j, j ≠ h → ((B j).card:ℚ) ≤ f j) :
    (∑ b, ((combineBox h B A b).card:ℚ)) ≤ a * ∏ j ∈ univ.erase h, f j := by
  have e (b : Column) : ((combineBox h B A b).card:ℚ) =
      ((A b).card:ℚ) * ∏ j ∈ univ.erase h, ((B j).card:ℚ) := by
    rw [combineBox,Fintype.card_piFinset,Nat.cast_prod,←mul_prod_erase _ _ (mem_univ h),if_pos rfl]
    congr 1
    exact prod_congr rfl fun j hj => by rw [if_neg (mem_erase.mp hj).1]
  simp_rw [e]
  rw [←sum_mul]
  exact mul_le_mul one (prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    (fun j hj => more j (mem_erase.mp hj).1)) (by positivity)
      ((sum_nonneg (fun _ _ => Nat.cast_nonneg _)).trans one)
#print axioms combineCount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial

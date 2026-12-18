import Alias29PinEndSimple
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Paired Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 9600
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
theorem nnPin (u t : ℕ) (g : Status) : 0 ≤ startPin u 9 t g := by
  cases g <;> simp only [startPin,siteRate] <;> positivity
theorem nnOrdinary (u : ℕ) (g : Status) (r : Run) : 0 ≤ ordinaryFee u g r := by
  unfold ordinaryFee
  exact div_nonneg (by split;exact nnPin ..; exact zero_le_one) (by positivity)
theorem nnBand (u : ℕ) (g : Status) (r : Run) (o : Option Pin) : 0 ≤ bandCost u g r o := by
  cases o
  · exact nnOrdinary ..
  exact nnPin ..
theorem nnGuard (u : ℕ) (g : Status) (r : Run) : 0 ≤ guardFee u g r := by
  rw [guardFee]
  split
  · exact mul_nonneg (nnPin ..) (by positivity)
  exact mul_nonneg (nnOrdinary ..) (by positivity)
def EndPlan.simple (t : EndPlan H) (g : H → Status) :=
  simpleGuard (g t.guard) (t.run t.guard) *
    ∏ j ∈ univ.erase t.guard, (simpleCost (g j) (t.run j) (t.marks j)*1020)
theorem feeSimple (hu : Width u) (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    {t : EndPlan H} (ok : t.fits g) (e : ∀ j, mature (g j) (t.run j) (t.marks j)) :
    t.fee u g ≤ t.simple g := by
  have z := guardCap hu (old t.guard) (ok.1 t.guard) (e t.guard)
  apply mul_le_mul z _ (prod_nonneg fun _ _ => mul_nonneg (nnBand ..) (by positivity)) ((nnGuard ..).trans z)
  apply prod_le_prod (fun _ _ => mul_nonneg (nnBand ..) (by positivity))
  intro j _
  exact mul_le_mul_of_nonneg_right (costCap hu (old j) (ok.1 j) (e j)) (by positivity)
#print axioms feeSimple
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial

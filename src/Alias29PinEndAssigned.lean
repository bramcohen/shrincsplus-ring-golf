import Alias29PinEndJoin
import Alias29PinEndColumn
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {X H : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
def guardFee (u : ℕ) (g : Status) (r : Run) :=
  if r=.dark then startPin u 9 44 g * (12*34070) else ordinaryFee u g r * (4*34070)
def windowAssigned (p : X → Path) (w : Path) (S : H → Finset X) (r : H → Run)
    (o : H → Option Pin) (h : H) :=
  combineBox h (fun j => bandBox p w (S j) (r j) (o j)) (testBox p w (pool p w (S h) (r h)))
theorem chargeAssigned (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    {r : H → Run} {o : H → Option Pin} (v : ∀ j, bandValid (g j) (r j) (o j))
    {h : H} (free : o h=none) :
    (∑ b, ((windowAssigned p w S r o h b).card:ℚ)) ≤
      M h * guardFee u (g h) (r h) * ∏ j ∈ univ.erase h, M j * bandCost u (g j) (r j) (o j)*1020 := by
  refine combineCount ?_ (fun j _ => priceBand hu hw (old j) (v j))
  rw [guardFee]
  split
  · rename_i e
    rw [e,testSum,←mul_assoc]
    apply payFresh hw (old h) (filter_subset _ _)
    intro x hx q
    have z : Models8 (p x) w .dark := (mem_filter.mp hx).2
    have t := carry (p x) w 36 7
    rw [z.2 7 (by decide), (sameCenter (p x) w 36 8).mpr q] at t
    contradiction
  · rw [←mul_assoc]
    exact testCenter hu hw (old h) (free ▸ v h)
#print axioms chargeAssigned
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial

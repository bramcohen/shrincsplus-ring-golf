import Uniform2754IncompleteD1RouteAudit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def routeCheck (k : ℕ) : Check → Check
  | .old => if k ≤ 3 then .old else .skip
  | other => other

def routeBucket (k : ℕ) : Check → ℕ
  | .old => min k 4
  | _ => 4

theorem keyUpdate (k bit : ℕ) (c : Check) (m : Marks) :
    m.update (min k 4) bit c =
      m.update (routeBucket k c) bit (routeCheck k c) := by
  cases c with
  | old =>
    by_cases small : k ≤ 3
    · simp [routeCheck,routeBucket,small]
    simp [routeCheck,small,min_eq_right (by omega : 4 ≤ k),Marks.update]
  | _ => rfl

theorem keyRoutes (phase k h : ℕ) (c : Check) (m : Marks) :
    maskRoutes phase (min k 4) h c m =
      maskRoutes phase (routeBucket k c) h (routeCheck k c) m := by
  unfold maskRoutes
  apply List.map_congr_left
  intro part _
  exact keyUpdate k _ c _

theorem keyPay (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State) (h : ℕ)
    (v : Move) (m : Marks) :
    routedPay p r t f s h v m =
      ((maskRoutes (t%4) (routeBucket s.center v.check) h (routeCheck s.center v.check) m).map
        (maskPay p r t f (target r t s {} v))).sum := by
  rw [routedPay,keyRoutes]

#print axioms keyPay
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

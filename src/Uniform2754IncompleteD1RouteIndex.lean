import Uniform2754IncompleteD1RouteKey

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def routeNumber (a k h : ℕ) : Check → ℕ
  | .skip => 3*h
  | .join => 3*h+1
  | .leave => 3*h+2
  | .old => if k ≤ 3 then 3*(a+1)+(k-a) else 3*h

def cellCheck (a i : ℕ) : Check :=
  if i < 3*(a+1) then
    if i%3 = 0 then .skip else if i%3 = 1 then .join else .leave
  else .old

def cellKeep (a i : ℕ) := if i < 3*(a+1) then i/3 else a
def cellBucket (a i : ℕ) := if i < 3*(a+1) then 4 else a+(i-3*(a+1))
def cellDest (a i : ℕ) :=
  if i < 3*(a+1) then i/3 + (if i%3 = 1 then 1 else 0) else a+(i-3*(a+1))

theorem routeNumberSpec {a k h : ℕ} (maxA : a ≤ 4) (le : a ≤ k) (keep : h ≤ a) (c : Check)
    (all : c = .old → h = a) :
    let i := routeNumber a k h c
    i < 7+2*a ∧ cellCheck a i = routeCheck k c ∧ cellKeep a i = h ∧
      cellBucket a i = routeBucket k c := by
  cases c with
  | skip | join | leave =>
    simp only [routeNumber,routeCheck,routeBucket]
    simp (disch := omega) only [cellCheck,cellKeep,cellBucket,if_pos,if_neg]
    exact ⟨by omega,trivial,by omega,trivial⟩
  | old =>
    have eq := all rfl
    subst h
    by_cases small : k ≤ 3
    · have large : ¬ 3*(a+1)+(k-a) < 3*(a+1) := by omega
      simp [routeNumber,cellCheck,cellKeep,cellBucket,routeCheck,routeBucket,small,large,
        min_eq_left (by omega : k ≤ 4)]
      omega
    have lt : 3*a < 3*(a+1) := by omega
    simp [routeNumber,cellCheck,cellKeep,cellBucket,routeCheck,routeBucket,small,lt,
      min_eq_right (by omega : 4 ≤ k)]
    omega

#print axioms routeNumberSpec
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

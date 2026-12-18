import Alias29ContactsPairWidth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 44000
set_option exponentiation.threshold 300000

def topMask (k e l : ℕ) :=
  fullCoeff 16 7 k (fun b => if b then l else e) ∅ false (k+e+l)
def looseMask (k e l : ℕ) := (if l=1 then 16 else 1) * 23120^(k+e+l+1)

theorem mask000 : topMask 0 0 0 ≤ looseMask 0 0 0 := by decide +kernel
theorem mask100 : topMask 1 0 0 ≤ looseMask 1 0 0 := by decide +kernel
theorem mask010 : topMask 0 1 0 ≤ looseMask 0 1 0 := by decide +kernel
theorem mask001 : topMask 0 0 1 ≤ looseMask 0 0 1 := by decide +kernel

theorem maskBound (k e l : ℕ) (h : k+e+l≤1) : topMask k e l ≤ looseMask k e l := by
  have p : (k=0 ∧ e=0 ∧ l=0) ∨ (k=1 ∧ e=0 ∧ l=0) ∨
      (k=0 ∧ e=1 ∧ l=0) ∨ (k=0 ∧ e=0 ∧ l=1) := by omega
  rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact mask000
  · exact mask100
  · exact mask010
  · exact mask001
#print axioms maskBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

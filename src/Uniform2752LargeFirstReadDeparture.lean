import Uniform2752LargeFirstReadIntervals

/-! When the prescribed near helper declines the arrival, it
uses one bit after the marker and leaves the center at distance
one. There is no additional label choice. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
open Finset Contacts Retained.Prefix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def otherSite (w : Path) (s : ℕ) : Site :=
  ⟨arrivalSite w s,Nat.mod_lt _ (by decide)⟩

def decline (w : Path) (s : ℕ) : Interval :=
  ⟨s,arrivalSite w s,s+1,(step (otherSite w s) (w.dir s)).val,true⟩

theorem decline_witness (p w : Path) (s : ℕ)
    (hit : (p.site s).val = arrivalSite w s)
    (bit : decide (p.dir s = !(w.dir s)) = false) :
    (decline w s).witness p w.dir := by
  have e : p.site s = otherSite w s := Fin.ext hit
  have dir : p.dir s = w.dir s := by
    cases a : p.dir s <;> cases b : w.dir s <;> simp_all
  refine ⟨hit,?_,?_⟩
  · change (p.site (s+1)).val = (step (otherSite w s) (w.dir s)).val
    rw [p.follows,e,dir]
  intro t ht he
  change s ≤ t at ht
  change t < s+1 at he
  rw [show t = s by omega,dir]

theorem decline_site (w : Path) (s : ℕ) :
    (decline w s).dst =
      ((w.site (s+1)).val + (if w.dir s then 1 else 2048)) % 2049 := by
  rw [w.follows]
  change (2*arrivalSite w s+(w.dir s).toNat)%2049 =
    ((2*(w.site s).val+(w.dir s).toNat)%2049+(if w.dir s then 1 else 2048))%2049
  unfold arrivalSite
  cases w.dir s <;> simp only [Bool.toNat_false,Bool.toNat_true,
    Bool.false_eq_true,if_true,if_false] <;> omega

#print axioms decline_witness
#print axioms decline_site
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank

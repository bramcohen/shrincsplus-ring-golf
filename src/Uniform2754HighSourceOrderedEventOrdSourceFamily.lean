import Uniform2754HighSourceOrderedEventOrdSourceShared
import Uniform2754HighSourceOrderedEventOrdSourceLimit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

structure Family where
  m : Nat
  alpha : Nat → Nat → Nat
  beta : Nat → Nat → Nat
  bias : Nat → Nat → Nat

namespace Family
variable (a : Family) (c : Clock)

/-- The unused invoice fields play no role in the rate checks. -/
def basis : Bill.Fields :=
  ⟨2^48,a.m,0,0,a.alpha,a.beta,fun _ => 0,1,fun _ => 0,1,1,fun _ => 0,fun _ _ => 0⟩

def floor (d : Nat) :=
  if c.tick d ≤ c.j then 2^48
  else 2^48-ceiling (a.bias d (c.column d%2)) (c.column d/2)

def Fits (f : Bill.Fields) : Prop :=
  f.m = a.m ∧ f.alpha = a.alpha ∧ f.beta = a.beta ∧ ∀ d < 4, f.miss d ≤ a.floor c d

variable {charges : Nat} (plans : Plans charges) (r : Assignment)

def checks (d b : Nat) := safe (Plans.subtotal plans r.site (c.g d) b a.m) (a.bias d b)

def defects :=
  r.ratings c a.basis +
    acc (fun d => if c.tick d ≤ c.j then 0
      else acc (fun b => if a.checks c plans r d b then 0 else 1) 2) 4

theorem below (h : a.defects c plans r = 0) (hm : a.m ≤ 8)
    (d : Nat) (hd : d < 4) (hj : c.column d < 26) :
    a.floor c d ≤ c.unpaid plans r.site a.m d := by
  unfold floor Clock.unpaid
  split
  · exact Nat.le_refl _
  next he =>
    unfold defects at h
    have ht := acc_zero (Nat.add_eq_zero_iff.mp h).2 hd
    rw [if_neg he] at ht
    have hs := acc_zero ht (Nat.mod_lt (c.column d) (by decide : 0 < 2))
    apply Plans.shared_bound _ _ _ _ _ _ hm hj
    split at hs
    · assumption
    contradiction

#print axioms below
end Family
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

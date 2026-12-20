import Uniform2754HighSourceOrderedEventOrdSourceApply

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

structure Segment where
  lo : Nat
  len : Nat
  base : Assignment
  word : Nat → Nat → Nat

namespace Segment
variable (s : Segment) (c : Clock) (a : Family) {charges : Nat} (plans : Plans charges)

def atPrefix (p : Nat) : Assignment :=
  {s.base with site := fun i => {s.base.site i with tc := p}}

def shared :=
  acc (fun d => if c.tick d ≤ c.j then 0 else
    acc (fun b => if safe (aggregate (s.word d) b a.m) (a.bias d b) then 0 else 1) 2) 4

def one (p : Nat) :=
  let r := s.atPrefix p
  r.ratings c a.basis +
    acc (fun d => if c.tick d ≤ c.j then 0 else
      acc (fun i => if dominates (Plans.vector plans (r.site i) (c.g d)) (s.word d i)
        then 0 else 1) a.m) 4

def failures := s.shared c a + acc (fun i => s.one c a plans (s.lo+i)) s.len

theorem common (h : s.shared c a = 0) : a.Shared c s.word := by
  intro d hd he b hb
  unfold shared at h
  have ht := acc_zero h hd
  rw [if_neg (Nat.not_le_of_lt he)] at ht
  have hh := acc_zero ht hb
  split at hh
  · assumption
  contradiction

theorem within (p : Nat) (h : s.one c a plans p = 0) :
    a.Within c s.word plans (s.atPrefix p) := by
  intro d hd he i hi j hj
  have ht := acc_zero (Nat.add_eq_zero_iff.mp h).2 hd
  rw [if_neg (Nat.not_le_of_lt he)] at ht
  have hh := acc_zero ht hi
  apply dominates_le _ _ _ _ hj
  split at hh
  · assumption
  contradiction

#print axioms within
end Segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

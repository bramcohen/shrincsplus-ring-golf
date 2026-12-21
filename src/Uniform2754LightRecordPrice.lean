import Uniform2754LightSourceChecks

/-! UNTESTED. Exact integer expansion of one first-payment transition.
The six menu groups and four hits include the saturated hit at s = k+n.
All arrival counts are retained, including those above the stage cut. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paired Reuse Paths Paired.Duty.Numeric
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

def recordFactor (p : Menu) (q : ℕ) (w : Window) (n g d : ℕ) :=
  let j := min w.y (q-w.k-w.x-n)
  p g (4+16*d+4*w.tx+(if j = 0 then 0 else w.ty)) *
    p g 2 ^ w.x * p g 3 ^ j * S ^ (q-w.k-w.x-n-j)

theorem recordFactor_eq (p : Menu) (q : ℕ) (w : Window) (n s : ℕ)
    (h : Bool) (d : ℕ) (hs : s ≤ w.k+n) :
    recordFactor p q w n (slotGroupIndex s h) d *
      (p (slotGroupIndex s h) 0 ^ s * p (slotGroupIndex s h) 1 ^ (w.k+n-s)) =
    P q p h true (Paired.Duty.fullStep w q (w.k+n) s d) := by
  have rem : q-w.x-(w.k+n) = q-w.k-w.x-n := by omega
  have left : q-s-(w.k+n-s)-w.x = q-w.k-w.x-n := by omega
  simp only [recordFactor, P, Paired.Duty.fullStep, rem, left, groupOf, slotGroupIndex]
  ac_rfl

def recordKernel (u b : ℕ) (p : Menu) (k n e g d : ℕ) :=
  slotPart (k+n) (fun s h t => slicedWord 5 u b k e (n-e) s false false h t *
    (p g 0 ^ s * p g 1 ^ (k+n-s))) g d

def recordPriceRow (u b q : ℕ) (p : Menu) (w : Window) (n : ℕ) :=
  if w.k+w.x+n ≤ q then
    (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) *
      ∑ e ∈ range (n+1), arrival u b q w n e *
        ∑ g ∈ range 6, ∑ d ∈ range 4, recordFactor p q w n g d * recordKernel u b p w.k n e g d
  else 0

theorem recordPriceRow_eq (u b q : ℕ) (p : Menu) (w : Window) (n : ℕ) :
    recordPriceRow u b q p w n =
      slicedCost 5 u b q w false false (incomingWord u b q w) (P q p) n := by
  unfold recordPriceRow slicedCost
  split
  · refine congrArg (_ * ·) ?_
    have group (e : ℕ) :
        (∑ g ∈ range 6, ∑ d ∈ range 4, recordFactor p q w n g d * recordKernel u b p w.k n e g d) =
          ∑ s ∈ range (w.k+n+1), ∑ h : Bool, ∑ t : Fin 4,
            recordFactor p q w n (slotGroupIndex s h) (slotHitIndex (w.k+n) s t) *
              (slicedWord 5 u b w.k e (n-e) s false false h t *
                (p (slotGroupIndex s h) 0 ^ s * p (slotGroupIndex s h) 1 ^ (w.k+n-s))) :=
      slot_group_dependent (w.k+n)
        (fun g s h t => slicedWord 5 u b w.k e (n-e) s false false h t *
          (p g 0 ^ s * p g 1 ^ (w.k+n-s))) (recordFactor p q w n)
    simp only [group, mul_sum, arrival_eq, slicedBill, sum_mul]
    rw [sum_comm (s := range (n+1))]
    refine sum_congr rfl fun s hs => ?_
    rw [sum_comm (s := range (n+1))]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm (s := range (n+1))]
    refine sum_congr rfl fun t _ => sum_congr rfl fun e _ => ?_
    rw [← recordFactor_eq p q w n s h _ (Nat.le_of_lt_succ (mem_range.mp hs))]
    unfold slotHitIndex lane
    ac_rfl
  · rfl

#print axioms recordPriceRow_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

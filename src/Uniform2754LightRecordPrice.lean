import Uniform2754ChainRadiusProofJointShiftCharge
import Uniform2754LightCostBridge
import Uniform2754LightSlotMenu
import Uniform2754LightSlotTail
import Uniform2754T2Sources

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
  · congr 1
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
    unfold slotHitIndex Reuse.lane
    ac_rfl
  · rfl

#print axioms recordPriceRow_eq
open Contacts Cover Batch
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse.Later

def recordPrice (u b q : ℕ) (p : Menu) (w : Window) :=
  ∑ n ∈ range (q+1), recordPriceRow u b q p w n

theorem recordPrice_eq (u b q : ℕ) (p : Menu) (w : Window) :
    recordPrice u b q p w = slicedPass 5 u b q w false false (P q p) :=
  sum_congr rfl fun n _ => recordPriceRow_eq u b q p w n

/-- One first transition before the remaining m priced stages. The first
transition adds no 1000/999 loss. This also covers the root with m = 6. -/
theorem recordPrice_bound (i : Fin 3) (q b m : ℕ) (p : Menu)
    (hu : Event.width i ≤ 64) (hq : q ≤ 28)
    (chainBound : ∀ h v, domain q v →
      (3999 * 999^m * H q) *
          slicedRoll 5 (Event.width i) q (fourFast gridUnit i q) m h true v ≤
        (4000 * 1000^m * rollUnit (Event.width i) q (rowUnit gridUnit q) m) *
          P q p h true v)
    (w : Window) (hw : domain q w) :
    (3999 * 999^m * H q) * slicedPass 5 (Event.width i) b q w false false
      (walk 5 (Event.width i) q (fourFast gridUnit i q) m) ≤
    (4000 * 1000^m * rollUnit (Event.width i) q (rowUnit gridUnit q) m) *
      recordPrice (Event.width i) b q p w := by
  rw [recordPrice_eq]
  refine lift_pass ?_ false false w hw
  intro h v hv
  rw [walkEq 5 (Event.width i) q (fourFast gridUnit i q) (by decide) hu hq m h true v hv.1]
  exact chainBound h v hv

#print axioms recordPrice_bound
/-- Convert the integer chain estimate and one reduced charge record
to the rational scale used by a ticket. The mass is the prefix denominator
for an interior stage and the binomial denominator at the root. -/
theorem recordScale (u b q m mass V ticket raw : ℕ) (x : ℕ × ℕ)
    (pos : 0 < x.2) (unit : 0 < mass * advanceUnit u b q V)
    (bound : (3999 * 999^m * H q) * ticket ≤ (4000 * 1000^m * V) * raw)
    (record : raw * x.2 ≤ x.1 * (mass * advanceUnit u b q (H q))) :
    (ticket : ℚ) / (mass * advanceUnit u b q V : ℕ) ≤
      ((x.1 : ℚ) / x.2) * (4000 / 3999 * (1000 / 999)^m) := by
  have hH : 0 < H q := by unfold H S; positivity
  have h : ticket * (x.2 * (3999 * 999^m)) ≤
      x.1 * (4000 * 1000^m) * (mass * advanceUnit u b q V) := by
    refine Nat.le_of_mul_le_mul_left ?_ hH
    calc
      _ = (3999 * 999^m * H q) * ticket * x.2 := by ac_rfl
      _ ≤ (4000 * 1000^m * V) * raw * x.2 := Nat.mul_le_mul_right _ bound
      _ = (4000 * 1000^m * V) * (raw * x.2) := by rw [Nat.mul_assoc]
      _ ≤ (4000 * 1000^m * V) * (x.1 * (mass * advanceUnit u b q (H q))) :=
        Nat.mul_le_mul_left _ record
      _ = _ := by unfold advanceUnit; ac_rfl
  rw [div_pow, div_mul_div_comm, div_mul_div_comm,
    div_le_div_iff₀ (by exact_mod_cast unit) (by positivity)]
  exact_mod_cast h

#print axioms recordScale
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

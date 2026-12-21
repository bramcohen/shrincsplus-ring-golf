import Uniform2754LightSlotMenu
import Uniform2754LightSlotTail
import Uniform2754LightCostBridge
import Uniform2754ChainRadiusProofJointShiftCharge

/-! UNTESTED. Interpret the kept and omitted rows against the sliced
source transition, using the same sliced word for every arrival count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Finset Paths Paired Paired.Duty.Numeric Paired.RapidRank
open Paired.Duty.RefinedGate.ArrivalExpansion
open _root_.Uniform2754.LightSlotGrid _root_.Uniform2754.LightSlotTail
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

def stepWord (u b : ℕ) (w : Window) (h : Bool) (e l s hb t : ℕ) :=
  slicedWord 5 u b w.k e l s h true (decide (hb = 1)) ⟨t % 4, Nat.mod_lt _ (by decide)⟩

def stepNext (q : ℕ) (w : Window) (F : Paired.Duty.Numeric.Kernel) (n hb s hit : ℕ) :=
  F (decide (hb = 1)) true (Paired.Duty.fullStep w q (w.k+n) s hit)

theorem sliced_bill (u b q : ℕ) (w : Window) (h : Bool) (F : Paired.Duty.Numeric.Kernel)
    (n : ℕ) :
    slicedCost 5 u b q w h true (incomingWord u b q w) F n =
      _root_.Uniform2754.LightSlotTail.billAt q u b (den u b) (16*radix b) w (stepWord u b w h) (stepNext q w F) n := by
  rw [slicedCost_eq_costN] <;> rfl

#print axioms sliced_bill

/-- The kept certificate covers the first rows at ratio 1999/2000.
The remaining rows use a separate grouped envelope with denominator d. -/
theorem sliced_grouped_step {ι : Type} (q cut u b d : ℕ) (hcut : cut ≤ q) (hd : 0 < d)
    (w : Window) (h : Bool) (P : ℕ → Paired.Duty.Numeric.Kernel)
    (size : w.k+w.x+w.y+w.z ≤ q) (hy : w.y = 0 → w.ty = 0) (hz : w.z = 0 → w.tz = 0)
    (J : ℕ → Finset ι) (menu upper : ℕ → ι → ℕ) (part : ℕ → ℕ → ι → ℕ)
    (hparts : ∀ n, cut+1 ≤ n → n ≤ q → ∀ e ≤ n,
      d * weightAt q (den u b) (16*radix b) w (stepWord u b w h) (stepNext q w (P (b+1))) n e ≤
        ∑ j ∈ J n, menu n j * part n e j)
    (hmax : ∀ n, cut+1 ≤ n → n ≤ q → ∀ e ≤ n, ∀ j ∈ J n, part n e j ≤ upper n j)
    (hk : 1999 * (∑ n ∈ range (cut+1),
      slicedCost 5 u b q w h true (incomingWord u b q w) (P (b+1)) n) ≤
        2000 * (advanceUnit u b q 1 * P b h true w))
    (hr : 2000 * packedSpill q cut (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate.ArrivalExpansion.groups w u b q) (groupedCap J menu upper) ≤
        d * (advanceUnit u b q 1 * P b h true w)) :
    999 * (∑ n ∈ range (q+1),
      slicedCost 5 u b q w h true (incomingWord u b q w) (P (b+1)) n) ≤
        1000 * advanceUnit u b q 1 * P b h true w := by
  simp only [sliced_bill] at hk ⊢
  rw [Nat.mul_assoc 1000]
  have bound := grouped_step q cut u b (den u b) (16*radix b) d 1
    (advanceUnit u b q 1 * P b h true w) hcut hd w (stepWord u b w h)
    (stepNext q w (P (b+1))) (groups_le w u b q size hy hz) J menu upper part hparts hmax
  simp only [one_mul] at bound
  exact bound hk hr

#print axioms sliced_grouped_step
/-- Lift the per-digit arrival inequality to a common denominator
independent of the row number. No division of the arrival count is used. -/
theorem runs_normalize (u b q n e digit : ℕ) (w : Window) (hn : n ≤ q)
    (hd : 4096 ∣ den u b)
    (hr : 2^32 * incomingWord u b q w (e+(q+1)*(n-e)) ≤ digit * (den u b / 4096)^n) :
    2^32 * (den u b)^(q-n) * incomingWord u b q w (e+(q+1)*(n-e)) ≤
      (den u b / 4096)^q * (4096^(q-n) * digit) := by
  let D := den u b / 4096
  have fac : (den u b)^(q-n) = 4096^(q-n) * D^(q-n) := by
    rw [← mul_pow, show 4096 * D = den u b from Nat.mul_div_cancel' hd]
  rw [Nat.mul_comm (2^32), Nat.mul_assoc]
  refine (Nat.mul_le_mul_left _ hr).trans_eq ?_
  change (den u b)^(q-n) * (digit * D^n) = D^q * (4096^(q-n) * digit)
  have powers : D^q = D^(q-n) * D^n := by rw [← pow_add, Nat.sub_add_cancel hn]
  rw [fac, powers]
  ring

#print axioms runs_normalize

/-- The small numeric loops in the kept and tail weights range over
the original outgoing Boolean and all four source hit values. -/
theorem step_weight (u b q n e : ℕ) (w : Window) (h : Bool) (F : Paired.Duty.Numeric.Kernel) :
    _root_.Uniform2754.LightCost.eWeight w.k n (stepWord u b w h) (stepNext q w F n) e =
      ∑ s ∈ range (w.k+n+1), ∑ j : Bool, ∑ t : Fin 4,
        slicedWord 5 u b w.k e (n-e) s h true j t *
          F j true (Paired.Duty.fullStep w q (w.k+n) s (if s = w.k+n then 0 else t.val)) := by
  unfold _root_.Uniform2754.LightCost.eWeight
  rw [lightSumTo_eq]
  refine sum_congr rfl fun s _ => ?_
  simp only [lightSumTo_eq, lightRangeTwo, lightRangeFour, lightBoolSum, lightFinFour,
    stepWord, stepNext]
  rfl

#print axioms step_weight

/-- Source numerator of a grouped literal, before the common row scales. -/
def slotTerm (u b k n e : ℕ) (h : Bool) (a : ℕ → ℕ → ℕ)
    (g s : ℕ) (j : Bool) (t : Fin 4) :=
  slicedWord 5 u b k e (n-e) s h true j t * a g 0 ^ s * a g 1 ^ (k+n-s)

def slotLiteral (u b q k n e : ℕ) (h : Bool) (a : ℕ → ℕ → ℕ) (g d : ℕ) :=
  slotPart (k+n) (slotTerm u b k n e h a g) g d *
    (2^24)^(q-(k+n)) * 4096^(q-n) * (16*radix b)^(q-(k+n))

/-- A common continuation bound transfers the check of each grouped
literal to a bound on the entire outgoing weight. -/
theorem slot_literal_bound (u b q n e Z : ℕ) (w : Window) (h : Bool)
    (F : Paired.Duty.Numeric.Kernel) (a menu M : ℕ → ℕ → ℕ)
    (hf : ∀ s ≤ w.k+n, ∀ (j : Bool) (t : Fin 4),
      Z * F j true (Paired.Duty.fullStep w q (w.k+n) s (slotHitIndex (w.k+n) s t)) ≤
        menu (slotGroupIndex s j) (slotHitIndex (w.k+n) s t) *
          a (slotGroupIndex s j) 0 ^ s * a (slotGroupIndex s j) 1 ^ (w.k+n-s) *
            (2^24)^(q-(w.k+n)))
    (hm : ∀ g < 6, ∀ d < 4, slotLiteral u b q w.k n e h a g d ≤ M g d) :
    4096^(q-n) * (16*radix b)^(q-(w.k+n)) *
      (Z * _root_.Uniform2754.LightCost.eWeight w.k n (stepWord u b w h) (stepNext q w F n) e) ≤
        ∑ g ∈ range 6, ∑ d ∈ range 4, menu g d * M g d := by
  let U := (2^24 : ℕ)^(q-(w.k+n))
  let B := 4096^(q-n) * (16*radix b)^(q-(w.k+n))
  let f := slotTerm u b w.k n e h a
  rw [step_weight]
  refine le_trans (b := B * (U * (∑ g ∈ range 6, ∑ d ∈ range 4,
      menu g d * slotPart (w.k+n) (f g) g d))) ?_ ?_
  · apply Nat.mul_le_mul_left
    rw [slot_group_dependent]
    simp only [mul_sum]
    refine sum_le_sum fun s hs => sum_le_sum fun j _ => sum_le_sum fun t _ => ?_
    have p := Nat.mul_le_mul_left (slicedWord 5 u b w.k e (n-e) s h true j t)
      (hf s (Nat.le_of_lt_succ (mem_range.mp hs)) j t)
    unfold f slotTerm U
    unfold slotHitIndex at p ⊢
    rw [Nat.mul_left_comm Z]
    exact p.trans_eq (by ring)
  · simp only [mul_sum]
    refine sum_le_sum fun g hg => sum_le_sum fun d hd => ?_
    refine le_trans ?_ (Nat.mul_le_mul_left (menu g d) (hm g (mem_range.mp hg) d (mem_range.mp hd)))
    unfold B U f slotLiteral
    exact le_of_eq (by ring)

#print axioms slot_literal_bound

/-- Combine the runs and grouped literal certificates. The factor
4096^(q-n) cancels within each summand before summing the kept rows. -/
theorem kept_packed_cost (q cut u b Z : ℕ) (w : Window) (h : Bool)
    (F : Paired.Duty.Numeric.Kernel) (run coeff : ℕ → ℕ → ℕ)
    (hcut : cut ≤ q) (hd : 4096 ∣ den u b) (hc : slotCount (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate.ArrivalExpansion.groups w u b q) ≤ q)
    (hr : ∀ n ≤ cut, w.k+w.x+n ≤ q → ∀ e ≤ n, 2^32 * incomingWord u b q w (e+(q+1)*(n-e)) ≤
        run n e * (den u b / 4096)^n)
    (hm : ∀ n ≤ cut, w.k+w.x+n ≤ q → ∀ e ≤ n,
      4096^(q-n) * (16*radix b)^(q-(w.k+n)) *
        (Z * _root_.Uniform2754.LightCost.eWeight w.k n (stepWord u b w h) (stepNext q w F n) e) ≤
        coeff n e) :
    2^32 * Z * (∑ n ∈ range (cut+1), slicedCost 5 u b q w h true (incomingWord u b q w) F n) ≤
      (den u b / 4096)^q * (∑ n ∈ range (cut+1), ∑ e ∈ range (n+1), coeff n e * run n e) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have lo := Nat.le_of_lt_succ (mem_range.mp hn)
  have hnq := lo.trans hcut
  rw [sliced_bill, billAt_eq _ _ _ _ _ _ _ _ hc n hnq, mul_sum, mul_sum]
  refine sum_le_sum fun e he => ?_
  have he' := Nat.le_of_lt_succ (mem_range.mp he)
  rw [table_entry q _ hc n hnq e he', _root_.Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate.ArrivalExpansion.entry,
    ← incomingWord_expansion u b q w, weightAt]
  split
  · rename_i ok
    have p := Nat.mul_le_mul (runs_normalize u b q n e (run n e) w hnq hd (hr n lo ok e he'))
      (hm n lo ok e he')
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (4096:ℕ)^(q-n))
    refine le_trans (le_of_eq ?_) (p.trans_eq ?_) <;> ring
  · simp

#print axioms kept_packed_cost

open _root_.Alias29.Radix _root_.Uniform2754.LightSlotRuns

/-- Read the triangular product at profile m and discharge the kept
hypothesis of sliced_grouped_step by a single integer comparison. -/
theorem kept_packed_check (q cut u b Z target L width g M m : ℕ) (w : Window) (h : Bool)
    (F : Paired.Duty.Numeric.Kernel) (c : ℕ → ℕ) (a : ℕ → ℕ → ℕ)
    (hcut : cut ≤ q) (hd : 4096 ∣ den u b) (hc : slotCount (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate.ArrivalExpansion.groups w u b q) ≤ q)
    (hz : 0 < Z) (len : L = (cut+1)*(cut+1+1)/2) (hL : 0 < L) (hg : g < width) (hm : m < M)
    (zero : ∀ i, L ≤ i → c i = 0)
    (hguard : ∀ r, _root_.Uniform2754.LightKronecker.conv c (fieldDigits L M a) r < 2^g)
    (hr : ∀ n ≤ cut, w.k+w.x+n ≤ q → ∀ e ≤ n, 2^32 * incomingWord u b q w (e+(q+1)*(n-e)) ≤
        a m (n*(n+1)/2+e) * (den u b / 4096)^n)
    (hw : ∀ n ≤ cut, w.k+w.x+n ≤ q → ∀ e ≤ n,
      4096^(q-n) * (16*radix b)^(q-(w.k+n)) *
        (Z * _root_.Uniform2754.LightCost.eWeight w.k n (stepWord u b w h) (stepNext q w F n) e) ≤
        c (L-1-(n*(n+1)/2+e)))
    (check : 1999 * ((den u b / 4096)^q *
      (((_root_.Alias29.Radix.encode (2^width) L c * _root_.Alias29.Radix.encode (2^width) (L*M) (fieldDigits L M a)) >>>
        (width*(L-1))) / (2^(L*width))^m % 2^g)) ≤ 2^32 * Z * (2000 * target)) :
    1999 * (∑ n ∈ range (cut+1), slicedCost 5 u b q w h true (incomingWord u b q w) F n) ≤
      2000 * target := by
  rw [shifted_triangle (cut+1) L width g M m len hL hg hm c a zero hguard] at check
  have bound := kept_packed_cost q cut u b Z w h F (fun n e => a m (n*(n+1)/2+e))
    (fun n e => c (L-1-(n*(n+1)/2+e))) hcut hd hc hr hw
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^32 * Z)
  rw [Nat.mul_left_comm _ 1999]
  exact (Nat.mul_le_mul_left 1999 bound).trans check

#print axioms kept_packed_check

/-- Use the same grouped numerator on omitted rows. Only the scalar
menu multiplier depends on the denominator normalization. -/
theorem slot_tail_parts (u b q n e Z : ℕ) (w : Window) (h : Bool)
    (F : Paired.Duty.Numeric.Kernel) (a menu : ℕ → ℕ → ℕ) (hd : 4096 ∣ den u b)
    (hf : w.k+w.x+n ≤ q → ∀ s ≤ w.k+n, ∀ (j : Bool) (t : Fin 4),
      Z * F j true (Paired.Duty.fullStep w q (w.k+n) s (slotHitIndex (w.k+n) s t)) ≤
        menu (slotGroupIndex s j) (slotHitIndex (w.k+n) s t) *
          a (slotGroupIndex s j) 0 ^ s * a (slotGroupIndex s j) 1 ^ (w.k+n-s) *
            (2^24)^(q-(w.k+n))) :
    Z * weightAt q (den u b) (16*radix b) w (stepWord u b w h) (stepNext q w F) n e ≤
      ∑ p ∈ (range 6 ×ˢ range 4),
        ((den u b / 4096)^(q-n) * menu p.1 p.2) * slotLiteral u b q w.k n e h a p.1 p.2 := by
  rw [weightAt, sum_product]
  split
  · rename_i ok
    have bound := slot_literal_bound u b q n e Z w h F a menu (slotLiteral u b q w.k n e h a)
      (hf ok) (fun _ _ _ _ => le_rfl)
    let D := den u b / 4096
    have fac : (den u b)^(q-n) = D^(q-n) * 4096^(q-n) := by
      rw [← mul_pow, show D * 4096 = den u b from Nat.div_mul_cancel hd]
    refine le_trans (le_of_eq ?_) ((Nat.mul_le_mul_left (D^(q-n)) bound).trans_eq ?_)
    · rw [fac]
      ring
    · simp only [mul_sum, Nat.mul_assoc, D]
  · rw [mul_zero]
    exact Nat.zero_le _

#print axioms slot_tail_parts

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse

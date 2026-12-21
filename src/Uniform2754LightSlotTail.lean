import Uniform2754LightSlotGridDot
import Uniform2754LightCostSwap

/-! UNTESTED. Account for arrivals above the packed cutoff separately.
Each omitted row uses its own bound on the contracted weight,
including the normalization powers and the occupancy check. -/
namespace Uniform2754.LightSlotTail
open Finset Uniform2754.LightCost Uniform2754.LightSlotGrid
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate.ArrivalExpansion
open Short2755.Primary.RootGame.Alias29.Reentry.Paired (Window)
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse (incomingWord incomingWord_expansion)
set_option maxHeartbeats 1400000

def weightAt (q D R : ℕ) (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) (n e : ℕ) :=
  if w.k+w.x+n ≤ q then
    D^(q-n) * R^(q-(w.k+n)) * eWeight w.k n W (F n) e
  else 0

def billAt (q u b D R : ℕ) (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) :=
  costN D R q w.k w.x n (incomingWord u b q w) W (F n)

theorem billAt_eq (q u b D R : ℕ) (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) (hc : slotCount (groups w u b q) ≤ q)
    (n : ℕ) (hn : n ≤ q) :
    billAt q u b D R w W F n =
      ∑ e ∈ range (n+1), table (rates (groups w u b q)) n e * weightAt q D R w W F n e := by
  rw [billAt, costN_by_e, sumTo_eq_range]
  by_cases h : w.k+w.x+n ≤ q
  · rw [if_pos h, mul_sum]
    refine sum_congr rfl fun e he => ?_
    change D^(q-n) * R^(q-(w.k+n)) *
      (incomingWord u b q w (e+(q+1)*(n-e)) * eWeight w.k n W (F n) e) =
      table (rates (groups w u b q)) n e * weightAt q D R w W F n e
    rw [weightAt, if_pos h, table_entry q _ hc n hn e (Nat.le_of_lt_succ (mem_range.mp he)),
      entry, incomingWord_expansion, mul_left_comm]
  · simp [h, weightAt]

/-- A pointwise upper rounding of the weights suffices for the kept
part of the check. The arrival counts are exact. The scale can include
the step multiplier, with a shared denominator for the rounded weights. -/
theorem kept_le (q cut u b D R scale den : ℕ) (hcut : cut ≤ q)
    (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hc : slotCount (groups w u b q) ≤ q) (upper : ℕ → ℕ → ℕ)
    (hu : ∀ n ≤ cut, ∀ e ≤ n, scale * weightAt q D R w W F n e ≤ den * upper n e) :
    scale * (∑ n ∈ range (cut+1), billAt q u b D R w W F n) ≤
      den * (∑ n ∈ range (cut+1), ∑ e ∈ range (n+1),
        upper n e * table (rates (groups w u b q)) n e) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn' := Nat.le_of_lt_succ (mem_range.mp hn)
  rw [billAt_eq q u b D R w W F hc n (hn'.trans hcut), mul_sum, mul_sum]
  refine sum_le_sum fun e he => ?_
  let t := table (rates (groups w u b q)) n e
  change scale * (t * weightAt q D R w W F n e) ≤ den * (upper n e * t)
  rw [Nat.mul_comm t, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right t (hu n hn' e (Nat.le_of_lt_succ (mem_range.mp he)))

#print axioms kept_le

def spillAt (q cut : ℕ) (xs : Rates) (cap : ℕ → ℕ) :=
  ∑ j ∈ range (q-cut), rowMass xs (cut+1+j) * cap (cut+1+j)

theorem full_le_at (q cut u b D R : ℕ) (hcut : cut ≤ q)
    (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hc : slotCount (groups w u b q) ≤ q) (cap : ℕ → ℕ)
    (hcap : ∀ n, cut+1 ≤ n → n ≤ q → ∀ e ≤ n, weightAt q D R w W F n e ≤ cap n) :
    (∑ n ∈ range (q+1), billAt q u b D R w W F n) ≤
      (∑ n ∈ range (cut+1), billAt q u b D R w W F n) + spillAt q cut (rates (groups w u b q)) cap := by
  rw [show q+1 = cut+1+(q-cut) by omega, sum_range_add, spillAt]
  refine Nat.add_le_add le_rfl (sum_le_sum fun j hj => ?_)
  have hj' := mem_range.mp hj
  let n := cut+1+j
  have hn : n ≤ q := by unfold n; omega
  change billAt q u b D R w W F n ≤ rowMass (rates (groups w u b q)) n * cap n
  rw [billAt_eq q u b D R w W F hc n hn, rowMass, sum_mul]
  exact sum_le_sum fun e he => Nat.mul_le_mul_left _
    (hcap n (by unfold n; omega) hn e (Nat.le_of_lt_succ (mem_range.mp he)))

#print axioms billAt_eq
#print axioms full_le_at

def weight (D R : ℕ) (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) (n e : ℕ) :=
  if w.k+w.x+n ≤ 16 then
    D^(16-n) * R^(16-(w.k+n)) * eWeight w.k n W (F n) e
  else 0

def bill (u b D R : ℕ) (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) :=
  costN D R 16 w.k w.x n (incomingWord u b 16 w) W (F n)

theorem bill_eq (u b D R : ℕ) (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) (hc : slotCount (groups w u b 16) ≤ 16)
    (n : ℕ) (hn : n ≤ 16) :
    bill u b D R w W F n =
      ∑ e ∈ range (n+1), table (rates (groups w u b 16)) n e * weight D R w W F n e := by
  exact billAt_eq 16 u b D R w W F hc n hn

def spill (xs : Rates) (cap : ℕ → ℕ) :=
  ∑ j ∈ range 8, rowMass xs (9+j) * cap (9+j)

theorem full_le (u b D R : ℕ) (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) (hc : slotCount (groups w u b 16) ≤ 16)
    (cap : ℕ → ℕ)
    (hcap : ∀ n, 9 ≤ n → n ≤ 16 → ∀ e ≤ n, weight D R w W F n e ≤ cap n) :
    (∑ n ∈ range 17, bill u b D R w W F n) ≤
      (∑ n ∈ range 9, bill u b D R w W F n) + spill (rates (groups w u b 16)) cap := by
  exact full_le_at 16 8 u b D R (by decide) w W F hc cap hcap

#print axioms bill_eq
#print axioms full_le

/-- Reserve one part in 2000 for the omitted rows. Both inputs are
integer comparisons, with no rounding of either ratio. -/
theorem combine_limits (full kept rest target : ℕ) (hs : full ≤ kept + rest)
    (hk : 1999 * kept ≤ 2000 * target) (hr : 2000 * rest ≤ target) :
    999 * full ≤ 1000 * target := by
  omega

theorem step_with_spill (q cut u b D R scale target : ℕ) (hcut : cut ≤ q)
    (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hc : slotCount (groups w u b q) ≤ q) (cap : ℕ → ℕ)
    (hcap : ∀ n, cut+1 ≤ n → n ≤ q → ∀ e ≤ n, weightAt q D R w W F n e ≤ cap n)
    (hk : 1999 * (scale * ∑ n ∈ range (cut+1), billAt q u b D R w W F n) ≤ 2000 * target)
    (hr : 2000 * (scale * spillAt q cut (rates (groups w u b q)) cap) ≤ target) :
    999 * (scale * ∑ n ∈ range (q+1), billAt q u b D R w W F n) ≤ 1000 * target := by
  have h := Nat.mul_le_mul_left scale (full_le_at q cut u b D R hcut w W F hc cap hcap)
  rw [Nat.mul_add] at h
  exact combine_limits _ _ _ _ h hk hr

#print axioms combine_limits
#print axioms step_with_spill

/-- A single packed word holds all row totals. Each group contributes
a power of a linear factor, with no expansion of the individual slots. -/
def rowCode (R : ℕ) : List SlotGroup → ℕ
  | [] => 1
  | g :: gs => (1 + g.early * R + g.late * R)^g.count * rowCode R gs

def packedSpill (q cut : ℕ) (gs : List SlotGroup) (cap : ℕ → ℕ) : ℕ :=
  let B := rowCode 1 gs + 1
  let word := rowCode B gs
  sumTo (fun j => word / B^(cut+1+j) % B * cap (cut+1+j)) (q-cut)

open Polynomial (eval_mul eval_pow eval_add eval_one eval_C eval_X)
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate (readEval)
open Alias29.Radix (unpack)

private theorem rowCode_eval (gs : List SlotGroup) (R : ℕ) :
    (series 0 gs).eval R = rowCode R gs := by
  induction gs with
  | nil => simp [series, rowCode]
  | cons g gs ih =>
    simp only [series, factor, rowCode, eval_mul, eval_pow, eval_add, eval_one, eval_C,
      eval_X, Nat.zero_add, pow_one, ih]

theorem rowCode_read (gs : List SlotGroup) (n : ℕ) :
    let B := rowCode 1 gs + 1
    rowCode B gs / B^n % B = rowMass (rates gs) n := by
  let B := rowCode 1 gs + 1
  have h : (series 0 gs).eval 1 < B := by
    rw [rowCode_eval]
    exact Nat.lt_succ_self _
  have digit (z i : ℕ) : unpack B z i = z / B^i % B := by
    induction i generalizing z with
    | zero => simp [unpack]
    | succ i ih => rw [unpack, ih, Nat.div_div_eq_div_mul, pow_succ']
  have eq := readEval (series 0 gs) B n h
  rw [digit, rowCode_eval, series_coeff, ← row_expansion] at eq
  exact eq

theorem packedSpill_eq (q cut : ℕ) (gs : List SlotGroup) (cap : ℕ → ℕ) :
    packedSpill q cut gs cap = spillAt q cut (rates gs) cap := by
  simp only [packedSpill, sumTo_eq_range, spillAt]
  refine sum_congr rfl fun j _ => ?_
  exact congrArg (fun x => x * cap (cut+1+j)) (rowCode_read gs (cut+1+j))

#print axioms rowCode_read
#print axioms packedSpill_eq

/-- Allow the row bounds to have a common denominator. Clearing it once
avoids rounding the cap of each row up to a whole unit. -/
theorem full_le_scaled (q cut u b D R den : ℕ) (hcut : cut ≤ q)
    (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hc : slotCount (groups w u b q) ≤ q) (cap : ℕ → ℕ)
    (hcap : ∀ n, cut+1 ≤ n → n ≤ q → ∀ e ≤ n, den * weightAt q D R w W F n e ≤ cap n) :
    den * (∑ n ∈ range (q+1), billAt q u b D R w W F n) ≤
      den * (∑ n ∈ range (cut+1), billAt q u b D R w W F n) +
        packedSpill q cut (groups w u b q) cap := by
  rw [show q+1 = cut+1+(q-cut) by omega, sum_range_add, Nat.mul_add,
    packedSpill_eq, spillAt]
  refine Nat.add_le_add le_rfl ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  let n := cut+1+j
  have hn : n ≤ q := by unfold n; omega
  change den * billAt q u b D R w W F n ≤ rowMass (rates (groups w u b q)) n * cap n
  rw [billAt_eq q u b D R w W F hc n hn, rowMass, sum_mul, mul_sum]
  refine sum_le_sum fun e he => ?_
  let x := table (rates (groups w u b q)) n e
  change den * (x * weightAt q D R w W F n e) ≤ x * cap n
  rw [Nat.mul_left_comm den x]
  exact Nat.mul_le_mul_left x (hcap n (by unfold n; omega) hn e (Nat.le_of_lt_succ (mem_range.mp he)))

#print axioms full_le_scaled

/-- A separate upper bound on each component before the menu sum.
For the packed check the component index is a pair of menu and age indices. -/
def groupedCap {ι : Type} (J : ℕ → Finset ι) (menu upper : ℕ → ι → ℕ) (n : ℕ) :=
  ∑ j ∈ J n, menu n j * upper n j

theorem grouped_step {ι : Type} (q cut u b D R den scale target : ℕ)
    (hcut : cut ≤ q) (hd : 0 < den)
    (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hc : slotCount (groups w u b q) ≤ q)
    (J : ℕ → Finset ι) (menu upper : ℕ → ι → ℕ) (part : ℕ → ℕ → ι → ℕ)
    (hparts : ∀ n, cut+1 ≤ n → n ≤ q → ∀ e ≤ n,
      den * weightAt q D R w W F n e ≤ ∑ j ∈ J n, menu n j * part n e j)
    (hmax : ∀ n, cut+1 ≤ n → n ≤ q → ∀ e ≤ n, ∀ j ∈ J n, part n e j ≤ upper n j)
    (hk : 1999 * (scale * ∑ n ∈ range (cut+1), billAt q u b D R w W F n) ≤ 2000 * target)
    (hr : 2000 * (scale * packedSpill q cut (groups w u b q) (groupedCap J menu upper)) ≤
      den * target) :
    999 * (scale * ∑ n ∈ range (q+1), billAt q u b D R w W F n) ≤ 1000 * target := by
  have hcap : ∀ n, cut+1 ≤ n → n ≤ q → ∀ e ≤ n,
      den * weightAt q D R w W F n e ≤ groupedCap J menu upper n := by
    intro n lo hi e he
    refine (hparts n lo hi e he).trans ?_
    unfold groupedCap
    exact sum_le_sum fun j hj => Nat.mul_le_mul_left _ (hmax n lo hi e he j hj)
  have hs := Nat.mul_le_mul_left scale
    (full_le_scaled q cut u b D R den hcut w W F hc _ hcap)
  rw [Nat.mul_add, Nat.mul_left_comm scale den, Nat.mul_left_comm scale den] at hs
  have kept := Nat.mul_le_mul_left den hk
  rw [Nat.mul_left_comm den 1999, Nat.mul_left_comm den 2000] at kept
  have result := combine_limits _ _ _ _ hs kept hr
  rw [Nat.mul_left_comm 999 den, Nat.mul_left_comm 1000 den] at result
  exact Nat.le_of_mul_le_mul_left result hd

#print axioms grouped_step
end Uniform2754.LightSlotTail

import Uniform2754CallsCensus
import Alias29Concrete

/-! The signing top and the three intervening hypertrees. The common
top is paid once. On an accepted frame the sibling cost is paid on
failure and is included in the next construction on success. -/
namespace Uniform2754.Calls.Hypertree
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Node Ans tr)
open Alias29.SearchCost (layer nodes topQ top_fee Space Hit gate gate_mean searchQ
  search_fee rootFail root_fail)
open Uniform2754.Signing (rows z zT zC sib Sr f signs)
open Alt131 (tree pL CT NX NS)
noncomputable section
open scoped Classical
set_option maxRecDepth 7500
set_option maxHeartbeats 1000000

abbrev TopTable := Orc Node Ans (tr (Alias29.SearchCost.index 3))
def topCalls (o : TopTable) := tree 3 - nodes 3 + topQ 3 o

theorem common_top :
    (𝔼 o, R ^ topCalls o) ≤ (z 0 : ℝ) := by
  have h := top_fee (i:=3) (by decide) (by decide) (tree 3 - nodes 3)
  rw [show tree 3 - nodes 3 + Alias29.SearchCost.count 3 = rows.getD 0 0 by decide +kernel] at h
  exact h.trans (row_bound 0 (by decide))

/-- Reserve a replay even when a search stops early. The non-root
nodes counted by the search price are deducted from the construction. -/
def base (i : ℕ) := tree i - nodes i + 1
def side (i : ℕ) := if i = 2 then 0 else Alt131.sibC (i+1)

theorem accounting (i : ℕ) (hi : i < 3) :
    layer i = i+1 ∧ Alias29.SearchCost.z i = R ∧
    Alias29.SearchCost.sr i = Alt131.SrN (i+1) ∧
    base i + Alias29.SearchCost.count i = rows.getD (4+i) 0 ∧
    base i + Alias29.SearchCost.total i ≤ rows.getD (8+(i+1)) 0 := by
  interval_cases i <;> exact ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel⟩

theorem side_le (i : ℕ) (hi : i < 3) : R ^ side i ≤ (sib (i+1) : ℝ) := by
  interval_cases i
  · exact row_bound 13 (by decide)
  · exact row_bound 14 (by decide)
  · norm_num [side,sib]

structure Input (i : ℕ) where
  t : ℕ
  set : Finset ℕ
  carry : t < CT (layer i)
  range : ∀ n ∈ set, n < NX (layer i)
  size : set.card = NS (layer i)

abbrev Tape (i : ℕ) := Space (tr i)
namespace Input
variable {i : ℕ} (r : Input i)
def good := gate (layer i) r.t r.set
def calls (a : Tape i) := base i + searchQ i r.good a
def fail := rootFail i r.t r.set

theorem hit (hi : i < 3) : Hit i r.good := by
  have h := gate_mean (i:=i) (by omega) r.carry r.set r.range
  rw [r.size] at h
  exact h

theorem failure (hi : i < 3) : pr r.fail ≤ (pL (i+1) : ℝ) := by
  rw [← (accounting i hi).1]
  exact root_fail (i:=i) (by omega) (by omega) r.carry r.set (r.hit hi)

theorem work (hi : i < 3) :
    (𝔼 a, R ^ r.calls a) ≤ (Sr (i+1) : ℝ) * (zT i : ℝ) := by
  obtain ⟨_,hr,hs,hc,_⟩ := accounting i hi
  have h := search_fee (i:=i) (by omega) (by omega) (r.hit hi)
  rw [hr,hs] at h
  have hp : 0 ≤ R := zero_le_one.trans rate_one
  simp only [calls,pow_add,←mul_expect]
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hp _)).trans ?_
  rw [mul_left_comm,←pow_add,hc,Sr,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (row_bound (4+i) (by omega)) (by positivity)

theorem hard (hi : i < 3) (a : Tape i) :
    R ^ r.calls a ≤ (zC (i+1) : ℝ) := by
  have c : searchQ i r.good a ≤ Alias29.SearchCost.total i := by
    unfold searchQ
    split
    · exact min_le_right _ _
    · exact le_rfl
  have h := (accounting i hi).2.2.2.2
  exact (pow_le_pow_right₀ rate_one ((Nat.add_le_add_left c (base i)).trans h)).trans
    (row_bound (8+(i+1)) (by omega))

def bill (a : Tape i) (s u : ℝ) :=
  if r.fail a then R ^ (r.calls a + side i) * u else R ^ r.calls a * s

theorem charge (hi : i < 3) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    (𝔼 a, r.bill a s u) ≤
      (Sr (i+1) : ℝ) * (zT i : ℝ) * s + (f (i+1) : ℝ) * u := by
  have hp : 0 ≤ R := zero_le_one.trans rate_one
  have pos := (pow_nonneg hp _).trans (side_le i hi)
  let b := (sib (i+1) : ℝ) * (zC (i+1) : ℝ)
  have hardSide (a : Tape i) : R ^ (r.calls a + side i) ≤ b := by
    rw [pow_add,mul_comm]
    exact mul_le_mul (side_le i hi) (r.hard hi a) (pow_nonneg hp _) pos
  have hb : 0 ≤ b := mul_nonneg pos
    (by exact_mod_cast zero_le_one.trans (signs.1 (i+1) (by omega)).2.2.1)
  calc
    _ ≤ 𝔼 a, (R ^ r.calls a * s + (if r.fail a then (1:ℝ) else 0) * b * u) := by
      refine expect_le_expect fun a _ => ?_
      unfold bill
      split
      · rw [one_mul]
        exact (mul_le_mul_of_nonneg_right (hardSide a) hu).trans
          (le_add_of_nonneg_left (mul_nonneg (pow_nonneg hp _) hs))
      · simp
    _ = (𝔼 a, R ^ r.calls a) * s + pr r.fail * b * u := by
      rw [expect_add_distrib,←expect_mul,←expect_mul,←expect_mul,pr]
    _ ≤ _ := by
      refine add_le_add (mul_le_mul_of_nonneg_right (r.work hi) hs)
        (mul_le_mul_of_nonneg_right ?_ hu)
      refine (mul_le_mul_of_nonneg_right (r.failure hi) hb).trans_eq ?_
      rw [f,Rat.cast_mul,Rat.cast_mul,mul_comm]
end Input

#print axioms common_top
#print axioms Input.charge
end
end Uniform2754.Calls.Hypertree

/-! Compose the upper searches in signing order. The inputs to a
later search may depend on the earlier tapes. The first search after a
reused owner may have an arbitrary tape. -/
namespace Uniform2754.Calls.Hypertree
open ShrincsGolfCandidate.Match Finset BigOperators
open Uniform2754.Signing (Sr zT zC f sib signs)
open Digest (Stage afterOld)
open Retry (Attempt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

abbrev Tail := Tape 1 × Tape 2
abbrev Path := Tape 0 × Tail

def step {i : ℕ} (r : Input i) (a : Tape i) (failure : Stage) (next : Attempt Stage) :
    Attempt Stage :=
  if r.fail a then ⟨r.calls a + side i,some failure⟩
  else ⟨r.calls a + next.calls,next.retry⟩

def price (a : Attempt Stage) (u : ℚ) := a.pay (fun _ => u)

theorem step_pay {i : ℕ} (r : Input i) (a : Tape i) (k : Stage)
    (v : Attempt Stage) (u : ℚ) :
    price (step r a k v) u = r.bill a (price v u) u := by
  by_cases h : r.fail a
  · simp [price,step,h,Attempt.pay,Input.bill]
  · simp [price,step,h,Attempt.pay,Input.bill,pow_add,mul_assoc]

def finish : Attempt Stage := ⟨Alt131.opC,none⟩

theorem finish_pay (u : ℚ) : price finish u ≤ (zT 3 : ℝ) := by
  simp only [price,finish,Attempt.pay,mul_one]
  exact row_bound 7 (by decide)

def nextPrice (i : ℕ) (s u : ℚ) := Sr (i+1) * zT i * s + f (i+1) * u
def lastPrice (u : ℚ) := nextPrice 2 (zT 3) u
def tailPrice (u : ℚ) := nextPrice 1 (lastPrice u) u

theorem pos {i : ℕ} (hi : i < 3) {s u : ℚ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    0 ≤ nextPrice i s u := by
  have h := signs.1 (i+1) (by omega)
  exact add_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans h.1)
    (zero_le_one.trans (signs.1 i (by omega)).2.1)) hs) (mul_nonneg h.2.2.2.2 hu)

theorem prices {u : ℚ} (hu : 0 ≤ u) :
    0 ≤ zT 3 ∧ 0 ≤ lastPrice u ∧ 0 ≤ tailPrice u ∧ 0 ≤ upperStages u := by
  have a := zero_le_one.trans (signs.1 3 (by decide)).2.1
  have b := pos (i:=2) (by decide) a hu
  have c := pos (i:=1) (by decide) b hu
  exact ⟨a,b,c,pos (i:=0) (by decide) c hu⟩

theorem lift {i : ℕ} (r : Input i) (a : Tape i) (k : Stage)
    {Y : Type} [Fintype Y] [Nonempty Y] (v : Y → Attempt Stage)
    {s u : ℚ} (h : (𝔼 y, price (v y) u) ≤ (s : ℝ)) :
    (𝔼 y, price (step r a k (v y)) u) ≤ r.bill a s u := by
  simp only [step_pay,Input.bill]
  by_cases e : r.fail a
  · simp [e]
  · simp only [if_neg e,←mul_expect]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans rate_one) _)

theorem layer_price {i : ℕ} (r : Input i) (hi : i < 3)
    {s u : ℚ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    (𝔼 a, r.bill a s u) ≤ (nextPrice i s u : ℝ) := by
  simpa only [nextPrice,Rat.cast_add,Rat.cast_mul] using
    r.charge hi (Rat.cast_nonneg.mpr hs) (Rat.cast_nonneg.mpr hu)

structure Program where
  first : Input 0
  second : Tape 0 → Input 1
  third : Tape 0 → Tape 1 → Input 2

namespace Program
variable (d : Program)

def last (a : Tape 0) (b : Tape 1) (c : Tape 2) := step (d.third a b) c .third finish
def tail (a : Tape 0) (x : Tail) := step (d.second a) x.1 .second (d.last a x.1 x.2)
def run (x : Path) := step d.first x.1 .first (d.tail x.1 x.2)

theorem last_le (a : Tape 0) (b : Tape 1) {u : ℚ} (hu : 0 ≤ u) :
    (𝔼 c, price (d.last a b c) u) ≤ (lastPrice u : ℝ) := by
  refine le_trans ?_ (layer_price (d.third a b) (by decide) (prices hu).1 hu)
  refine ex_le_ex fun c => ?_
  rw [last,step_pay,Input.bill,Input.bill]
  split
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (finish_pay u) (pow_nonneg (zero_le_one.trans rate_one) _)

theorem tail_le (a : Tape 0) {u : ℚ} (hu : 0 ≤ u) :
    (𝔼 x, price (d.tail a x) u) ≤ (tailPrice u : ℝ) := by
  rw [ex_prod]
  refine le_trans ?_ (layer_price (d.second a) (by decide) (prices hu).2.1 hu)
  exact ex_le_ex fun b => lift (d.second a) b .second (d.last a b) (d.last_le a b hu)

theorem run_le {u : ℚ} (hu : 0 ≤ u) :
    (𝔼 x, price (d.run x) u) ≤ (upperStages u : ℝ) := by
  rw [ex_prod]
  refine le_trans ?_ (layer_price d.first (by decide) (prices hu).2.2.1 hu)
  exact ex_le_ex fun a => lift d.first a .first (d.tail a) (d.tail_le a hu)

theorem reuse (a : Tape 0) {u : ℚ} (hu : 0 ≤ u) :
    (𝔼 x : Tail, price (d.run (a,x)) u) ≤
      ((zC 1 * (tailPrice u + sib 1 * u) : ℚ) : ℝ) := by
  refine (lift d.first a .first (d.tail a) (d.tail_le a hu)).trans ?_
  have h := d.first.hard (by decide) a
  have hz : 0 ≤ (zC 1 : ℝ) := (pow_nonneg (zero_le_one.trans rate_one) _).trans h
  have ht : 0 ≤ (tailPrice u : ℝ) := Rat.cast_nonneg.mpr (prices hu).2.2.1
  have hq : 0 ≤ (u : ℝ) := Rat.cast_nonneg.mpr hu
  have hs : 0 ≤ (sib 1 : ℝ) :=
    Rat.cast_nonneg.mpr (zero_le_one.trans (signs.1 1 (by decide)).2.2.2.1)
  rw [Rat.cast_mul,Rat.cast_add,Rat.cast_mul,Input.bill]
  split
  · rw [pow_add,mul_assoc]
    exact mul_le_mul h ((mul_le_mul_of_nonneg_right (side_le 0 (by decide)) hq).trans
      (le_add_of_nonneg_left ht)) (mul_nonneg (pow_nonneg (zero_le_one.trans rate_one) _) hq) hz
  · exact mul_le_mul h (le_add_of_nonneg_right (mul_nonneg hs hq)) ht hz
end Program

#print axioms Program.reuse
#print axioms Program.run_le
end
end Uniform2754.Calls.Hypertree

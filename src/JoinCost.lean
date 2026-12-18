import HistoryBill
import PooledBill
namespace Short2755.Primary.Grid.Join
open Shared PathRepair RepairPool Windows Credit Coverage
set_option maxHeartbeats 5000000

structure Entry where
  slot : ℕ
  q : ℕ
  ok : eligible slot q
  items : List (Item slot q)
  weight : ℚ
  pos : 0 ≤ weight
  residual : ℚ
  valid : 0 ≤ residual
  observed : ℚ
  nonneg : 0 ≤ observed
  dominates : observed ≤ gross (full (items.map Item.pair)) + residual

namespace Entry
def paths (e : Entry) := e.items.map Item.pair
def baseCost (e : Entry) := price (gross (old e.paths))
def growth (e : Entry) :=
  let x := gross (old e.paths)
  let y := gross (full e.paths)-x
  min (y * clip (x+y/2)/(2*d .equal))
    ((e.items.map fee).sum - diag (old e.paths) + min (newCross e.paths) (spare e.paths)/(4*d .equal))
def supplement (e : Entry) :=
  min e.residual (e.residual*clip (gross (full e.paths) + e.residual/2)/(2*d .equal))
def charge (e : Entry) := e.weight * (e.baseCost + e.growth + e.supplement)
def excess (e : Entry) := e.weight * (e.observed - clip e.observed)
def square (e : Entry) := e.weight * (clip e.observed)^2

theorem bound (e : Entry) : e.excess + e.square/(4*d .equal) ≤ e.charge := by
  have h : price (gross (full e.paths)) ≤ e.baseCost + e.growth := by
    simpa only [add_zero, baseCost, growth, paths] using history e.ok e.items 0 le_rfl
  have f := midpoint (x:=gross (full e.paths)) e.valid
  have g := Flex.fullIncrement (x:=gross (full e.paths)) e.valid
  have k : price (gross (full e.paths)+e.residual) ≤ price (gross (full e.paths)) + e.supplement := by
    unfold supplement
    rw [← min_add_add_left]
    exact le_min g (by linarith only [f])
  unfold excess square charge
  rw [mul_div_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((monotone e.nonneg e.dominates).trans
    (k.trans (add_le_add h le_rfl))) e.pos
end Entry

theorem integrate (es : List Entry) :
    (es.map Entry.excess).sum + (es.map Entry.square).sum/(4*d .equal) ≤
      (es.map Entry.charge).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,add_div]
    exact le_trans (le_of_eq (by ring)) (add_le_add e.bound ih)

-- The inputs concern separate raw moments and a finite weighted distribution.
structure Witness (w : Row) (r : Raw) where
  es : List Entry
  extra : ℚ
  mean : (r.norm 0).m ≤ (part false w).m + Flex.ratio*(part true w).m
  high : (r.norm 0).u ≤ (Flex.t w).u
  fire : (r.norm 0).f ≤ (Flex.t w).f
  heavy : 0 ≤ (r.norm 0).h ∧ (r.norm 0).h ≤ (r.norm 0).m
  lower : (r.norm 0).h ≤ Flex.payAll r
  path : acc*r.path (D .equal)*2^127 ≤
    (part false w).h + (part false w).l + (es.map Entry.excess).sum + extra
  variance : (r.norm 0).v ≤ (part false w).v + (es.map Entry.square).sum

theorem connect {w : Row} {r : Raw} (s : Witness w r)
    (fit : (s.es.map Entry.charge).sum + s.extra ≤ Flex.active w) :
    Flex.Bounds w r := by
  refine ⟨s.mean,s.high,s.fire,s.heavy,s.lower,?_⟩
  have hd := (repricing .equal).1
  have v := div_le_div_of_nonneg_right s.variance (show 0 ≤ 4*d .equal by positivity)
  rw [add_div] at v
  unfold Flex.payAll Shared.payAll Flex.budget Flex.inactive Shared.inactive
  linarith only [s.path, v, integrate s.es, fit]
#print axioms Entry.bound
#print axioms integrate
#print axioms connect
end Short2755.Primary.Grid.Join

import Uniform2754LightLiveLast
import Uniform2754LightCost

/-! UNTESTED. Init-only. A computed fitting tag row for `liveLastTile`. For the last-stage cap the tile asks, for every
window `(k, x, y, z, a, c, d)` and side `h`, that `liveScale = 0` or `value h k x y z a c d <= row idx * liveScale`, where
`idx = 64 * (3 * h.toNat + min k 2) + (16 * a + 4 * c + d)`. `fitRow` gives each index the sum, over all windows and
sides that map to it, of the rounded-up quotient `need scale value`; `liveLastTile_fit` shows that this row passes the tile
for every `value`, whenever `k + x <= q`. So the tag cache of the last stage can be computed from `value` instead of
supplied. No `sorry`. -/
namespace Uniform2754.LightLiveFit
open Uniform2754.LightPriceDigits (liveScale rangeSize liveLastTile)
open Uniform2754.LightCost (sumTo sumTo_succ)

theorem le_sumTo (f : Nat → Nat) (i n : Nat) (h : i < n) : f i ≤ sumTo f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumTo_succ]
    by_cases hi : i < n
    · exact Nat.le_trans (ih hi) (Nat.le_add_right _ _)
    · have e : i = n := by omega
      subst e
      exact Nat.le_add_left _ _

/-- The rounded-up quotient `value / scale`, zero for a zero scale. -/
def need (s v : Nat) : Nat := if s = 0 then 0 else (v + (s-1)) / s

theorem le_need_mul (s v : Nat) (hs : s ≠ 0) : v ≤ need s v * s := by
  unfold need
  rw [if_neg hs]
  have h := Nat.lt_div_mul_add (a := v + (s-1)) (b := s) (Nat.pos_of_ne_zero hs)
  omega

variable (q D : Nat) (p : Nat → Nat → Nat)
  (value : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)

def term (h : Bool) (k x y z a c d idx : Nat) : Nat :=
  if 64*(3*h.toNat + min k 2) + (16*a+4*c+d) = idx then
    need (liveScale q D k x y z p h) (value h k x y z a c d) else 0

def sD (h : Bool) (k x y z a c idx : Nat) : Nat :=
  sumTo (fun d => term q D p value h k x y z a c d idx) (rangeSize z)

def sC (h : Bool) (k x y z a idx : Nat) : Nat :=
  sumTo (fun c => sD q D p value h k x y z a c idx) (rangeSize y)

def sA (h : Bool) (k x y z idx : Nat) : Nat :=
  sumTo (fun a => sC q D p value h k x y z a idx) (rangeSize x)

def sZ (h : Bool) (k x y idx : Nat) : Nat :=
  sumTo (fun z => sA q D p value h k x y z idx) (q-k-x-y+1)

def sY (h : Bool) (k x idx : Nat) : Nat :=
  sumTo (fun y => sZ q D p value h k x y idx) (q-k-x+1)

def sX (h : Bool) (k idx : Nat) : Nat :=
  sumTo (fun x => sY q D p value h k x idx) (q+1-k)

def sK (h : Bool) (idx : Nat) : Nat :=
  sumTo (fun k => sX q D p value h k idx) (q+1)

/-- The computed tag row of the last stage. -/
def fitRow (idx : Nat) : Nat := sK q D p value false idx + sK q D p value true idx

theorem need_le_fitRow (h : Bool) (k x y z a c d : Nat) (hk : k < q+1) (hx : x < q+1-k)
    (hy : y < q-k-x+1) (hz : z < q-k-x-y+1) (ha : a < rangeSize x) (hc : c < rangeSize y)
    (hd : d < rangeSize z) :
    need (liveScale q D k x y z p h) (value h k x y z a c d) ≤
      fitRow q D p value (64*(3*h.toNat + min k 2) + (16*a+4*c+d)) := by
  have e0 : need (liveScale q D k x y z p h) (value h k x y z a c d) ≤
      term q D p value h k x y z a c d (64*(3*h.toNat + min k 2) + (16*a+4*c+d)) := by
    unfold term
    simp
  have e1 := le_sumTo (fun d => term q D p value h k x y z a c d
    (64*(3*h.toNat + min k 2) + (16*a+4*c+d))) d (rangeSize z) hd
  have e2 := le_sumTo (fun c => sD q D p value h k x y z a c
    (64*(3*h.toNat + min k 2) + (16*a+4*c+d))) c (rangeSize y) hc
  have e3 := le_sumTo (fun a => sC q D p value h k x y z a
    (64*(3*h.toNat + min k 2) + (16*a+4*c+d))) a (rangeSize x) ha
  have e4 := le_sumTo (fun z => sA q D p value h k x y z
    (64*(3*h.toNat + min k 2) + (16*a+4*c+d))) z (q-k-x-y+1) hz
  have e5 := le_sumTo (fun y => sZ q D p value h k x y
    (64*(3*h.toNat + min k 2) + (16*a+4*c+d))) y (q-k-x+1) hy
  have e6 := le_sumTo (fun x => sY q D p value h k x
    (64*(3*h.toNat + min k 2) + (16*a+4*c+d))) x (q+1-k) hx
  have e7 := le_sumTo (fun k => sX q D p value h k
    (64*(3*h.toNat + min k 2) + (16*a+4*c+d))) k (q+1) hk
  unfold fitRow
  cases h
  · exact Nat.le_trans e0 (Nat.le_trans e1 (Nat.le_trans e2 (Nat.le_trans e3 (Nat.le_trans e4
      (Nat.le_trans e5 (Nat.le_trans e6 (Nat.le_trans e7 (Nat.le_add_right _ _))))))))
  · exact Nat.le_trans e0 (Nat.le_trans e1 (Nat.le_trans e2 (Nat.le_trans e3 (Nat.le_trans e4
      (Nat.le_trans e5 (Nat.le_trans e6 (Nat.le_trans e7 (Nat.le_add_left _ _))))))))

theorem liveLastTile_fit (k x : Nat) (hkx : k + x ≤ q) :
    liveLastTile q D k x p value (fitRow q D p value) = true := by
  unfold liveLastTile
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  intro y hy z hz a ha c hc d hd
  have side : ∀ h : Bool, liveScale q D k x y z p h = 0 ∨
      value h k x y z a c d ≤ fitRow q D p value (64*(3*h.toNat + min k 2) + (16*a+4*c+d)) *
        liveScale q D k x y z p h := by
    intro h
    by_cases hs : liveScale q D k x y z p h = 0
    · exact Or.inl hs
    · exact Or.inr (Nat.le_trans (le_need_mul _ _ hs) (Nat.mul_le_mul_right _
        (need_le_fitRow q D p value h k x y z a c d (by omega) (by omega) hy hz ha hc hd)))
  exact ⟨side false, side true⟩

#print axioms liveLastTile_fit
end Uniform2754.LightLiveFit

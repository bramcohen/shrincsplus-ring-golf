import Uniform2754LightLiveLast
import Uniform2754LightCost

/-! UNTESTED. Init-only. A computed fitting tag row for `liveLastTile`. For the last-stage cap the tile asks, for every
window `(k, x, y, z, a, c, d)` and side `h`, that `liveScale = 0` or `value h k x y z a c d <= row idx * liveScale`, where
`idx = 64 * (3 * h.toNat + min k 2) + (16 * a + 4 * c + d)`. `fitRow idx` decodes `idx` directly into the side, `min k 2` and
`a, c, d`, and takes the maximum of the rounded-up quotients `need scale value` over the remaining `k, x, y, z`;
`liveLastTile_fit` shows this row passes the tile for every `value`, whenever `k + x <= q`. So the tag cache of the last stage
can be computed from `value` instead of supplied, and the row is tight (a maximum, not a sum). No `sorry`. -/
namespace Uniform2754.LightLiveFit
open Uniform2754.LightPriceDigits (liveScale rangeSize rangeSize_le liveLastTile)
open Uniform2754.LightCost (sumTo)

def maxTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (maxTo f n) (f n)

theorem le_maxTo (f : Nat → Nat) (i n : Nat) (h : i < n) : f i ≤ maxTo f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    show f i ≤ max (maxTo f n) (f n)
    by_cases hi : i < n
    · exact Nat.le_trans (ih hi) (Nat.le_max_left _ _)
    · have e : i = n := by omega
      subst e
      exact Nat.le_max_right _ _

/-- The rounded-up quotient `value / scale`, zero for a zero scale. -/
def need (s v : Nat) : Nat := if s = 0 then 0 else (v + (s-1)) / s

theorem le_need_mul (s v : Nat) (hs : s ≠ 0) : v ≤ need s v * s := by
  unfold need
  rw [if_neg hs]
  have h := Nat.lt_div_mul_add (a := v + (s-1)) (b := s) (Nat.pos_of_ne_zero hs)
  omega

variable (q D : Nat) (p : Nat → Nat → Nat)
  (value : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)

def cell (h : Bool) (k x y z a c d : Nat) : Nat :=
  if a < rangeSize x ∧ c < rangeSize y ∧ d < rangeSize z then
    need (liveScale q D k x y z p h) (value h k x y z a c d) else 0

def mZ (h : Bool) (k x y a c d : Nat) : Nat :=
  maxTo (fun z => cell q D p value h k x y z a c d) (q-k-x-y+1)

def mY (h : Bool) (k x a c d : Nat) : Nat :=
  maxTo (fun y => mZ q D p value h k x y a c d) (q-k-x+1)

def mX (h : Bool) (k a c d : Nat) : Nat :=
  maxTo (fun x => mY q D p value h k x a c d) (q+1-k)

def mK (h : Bool) (m a c d : Nat) : Nat :=
  maxTo (fun k => if min k 2 = m then mX q D p value h k a c d else 0) (q+1)

/-- The computed tag row of the last stage: decode the index, then take the maximum over `k, x, y, z`. -/
def fitRow (idx : Nat) : Nat :=
  mK q D p value ((idx/64/3) == 1) ((idx/64)%3) ((idx%64)/16) ((idx%16)/4) (idx%4)

theorem need_le_fitRow (h : Bool) (k x y z a c d : Nat) (hk : k < q+1) (hx : x < q+1-k)
    (hy : y < q-k-x+1) (hz : z < q-k-x-y+1) (ha : a < rangeSize x) (hc : c < rangeSize y)
    (hd : d < rangeSize z) :
    need (liveScale q D k x y z p h) (value h k x y z a c d) ≤
      fitRow q D p value (64*(3*h.toNat + min k 2) + (16*a+4*c+d)) := by
  have ra := rangeSize_le x
  have rc := rangeSize_le y
  have rd := rangeSize_le z
  have hh : h.toNat ≤ 1 := by cases h <;> decide
  have d1 : (64*(3*h.toNat + min k 2) + (16*a+4*c+d))/64/3 = h.toNat := by omega
  have d2 : ((64*(3*h.toNat + min k 2) + (16*a+4*c+d))/64)%3 = min k 2 := by omega
  have d3 : ((64*(3*h.toNat + min k 2) + (16*a+4*c+d))%64)/16 = a := by omega
  have d4 : ((64*(3*h.toNat + min k 2) + (16*a+4*c+d))%16)/4 = c := by omega
  have d5 : (64*(3*h.toNat + min k 2) + (16*a+4*c+d))%4 = d := by omega
  have hb : (h.toNat == 1) = h := by cases h <;> rfl
  have e0 : need (liveScale q D k x y z p h) (value h k x y z a c d) ≤
      cell q D p value h k x y z a c d := by
    unfold cell
    rw [if_pos ⟨ha, hc, hd⟩]
    exact Nat.le_refl _
  have e1 := le_maxTo (fun z => cell q D p value h k x y z a c d) z (q-k-x-y+1) hz
  have e2 := le_maxTo (fun y => mZ q D p value h k x y a c d) y (q-k-x+1) hy
  have e3 := le_maxTo (fun x => mY q D p value h k x a c d) x (q+1-k) hx
  have e4 := le_maxTo (fun k' => if min k' 2 = min k 2 then mX q D p value h k' a c d else 0) k (q+1) hk
  unfold fitRow
  rw [d1, d2, d3, d4, d5, hb]
  refine Nat.le_trans e0 (Nat.le_trans e1 (Nat.le_trans e2 (Nat.le_trans e3 ?_)))
  have e5 : mX q D p value h k a c d ≤ (fun k' => if min k' 2 = min k 2 then mX q D p value h k' a c d else 0) k := by
    simp
  exact Nat.le_trans e5 e4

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

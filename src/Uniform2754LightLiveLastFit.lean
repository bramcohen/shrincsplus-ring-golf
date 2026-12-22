import Uniform2754LightLiveLast
import Uniform2754LightCost

/-! UNTESTED. Init-only. A computed fitting tag row for `liveLastTile`. For the last-stage cap the tile asks, for every
window `(k, x, y, z, a, c, d)` and side `h`, that `liveScale = 0` or `value h k x y z a c d <= row idx * liveScale`, where
`idx = 64 * (3 * h.toNat + min k 2) + (16 * a + 4 * c + d)`. `fitRow idx` decodes `idx` directly into the side, `min k 2` and
`a, c, d`, and takes the maximum of the rounded-up quotients `need scale value` over the remaining `k, x, y, z`. The
loops skip whole subtrees that cannot occur: the `x` loop is empty unless `a < rangeSize x`, the `y` loop unless
`c < rangeSize y`, the `z` loop unless `d < rangeSize z`. `liveLastTile_fit` shows this row passes the tile for every
`value`, whenever `k + x <= q`. So the tag cache of the last stage can be computed from `value` instead of supplied, and
the row is tight (a maximum, not a sum). No `sorry`. -/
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

theorem maxTo_cons (g : Nat → Nat) (n : Nat) :
    maxTo g (n+1) = max (g 0) (maxTo (fun j => g (j+1)) n) := by
  induction n with
  | zero =>
    show max (maxTo g 0) (g 0) = max (g 0) (maxTo (fun j => g (j+1)) 0)
    show max 0 (g 0) = max (g 0) 0
    omega
  | succ n ih =>
    show max (maxTo g (n+1)) (g (n+1)) = max (g 0) (max (maxTo (fun j => g (j+1)) n) (g (n+1)))
    rw [ih]
    omega

theorem le_ite_of (P : Prop) [Decidable P] (h : P) (v : Nat) : v ≤ if P then v else 0 := by
  rw [if_pos h]
  exact Nat.le_refl _

/-- The rounded-up quotient `value / scale`, zero for a zero scale. -/
def need (s v : Nat) : Nat := if s = 0 then 0 else (v + (s-1)) / s

/-- `need` that answers a zero value before looking at the scale (`need s 0 = 0` for every `s`), so a zero value never
forces the scale. `need` itself is unchanged. -/
def needFast (s v : Nat) : Nat := if v = 0 then 0 else need s v

theorem needFast_eq (s v : Nat) : needFast s v = need s v := by
  unfold needFast
  by_cases hv : v = 0
  · subst hv
    unfold need
    by_cases hs : s = 0
    · rw [if_pos rfl, if_pos hs]
    · rw [if_pos rfl, if_neg hs]
      exact (Nat.div_eq_of_lt (by omega)).symm
  · rw [if_neg hv]

theorem le_need_mul (s v : Nat) (hs : s ≠ 0) : v ≤ need s v * s := by
  unfold need
  rw [if_neg hs]
  have h := Nat.lt_div_mul_add (a := v + (s-1)) (b := s) (Nat.pos_of_ne_zero hs)
  omega

variable (q D : Nat) (p : Nat → Nat → Nat)
  (value : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)

/-- The part of `liveScale` common to every `z` for fixed `h, k, x, y`. -/
def scalePrefix (D k x y : Nat) (p : Nat → Nat → Nat) (h : Bool) : Nat :=
  let g := 3*h.toNat + min k 2
  D * p g 0 ^ k * p g 1 ^ x * p g 2 ^ y

/-- `liveScale` as the shared prefix times `p g 3 ^ z`, then the shift. -/
def scaleAt (q D k x y z : Nat) (p : Nat → Nat → Nat) (h : Bool) : Nat :=
  let g := 3*h.toNat + min k 2
  (scalePrefix D k x y p h * p g 3 ^ z) <<< (24 * (q-k-x-y-z))

theorem liveScale_factor (q D k x y z : Nat) (p : Nat → Nat → Nat) (h : Bool) :
    liveScale q D k x y z p h = scaleAt q D k x y z p h := rfl

/-- Incremental form for the `z` loop: one more `z` multiplies the unshifted part by `p g 3` and removes `24` from the
shift, so `scaleAt (z+1)` shifted left by `24` is `p g 3` times `scaleAt z`. -/
theorem scaleAt_succ_shift (q D k x y z : Nat) (p : Nat → Nat → Nat) (h : Bool) (hz : z + 1 ≤ q-k-x-y) :
    scaleAt q D k x y (z+1) p h <<< 24 = p (3*h.toNat + min k 2) 3 * scaleAt q D k x y z p h := by
  have e : 24 * (q-k-x-y-z) = 24 * (q-k-x-y-(z+1)) + 24 := by omega
  simp only [scaleAt, Nat.shiftLeft_eq]
  rw [e, Nat.pow_succ, Nat.pow_add 2 (24 * (q-k-x-y-(z+1))) 24]
  ac_rfl

/-- On the boundary `q = k + x + y` with `z = 0` the scale is the prefix itself. -/
theorem liveScale_boundary (q D k x y : Nat) (p : Nat → Nat → Nat) (h : Bool) (hq : q = k + x + y) :
    liveScale q D k x y 0 p h = scalePrefix D k x y p h := by
  have e : q-k-x-y = 0 := by omega
  rw [liveScale_factor]
  simp [scaleAt, e]

def cell (h : Bool) (k x y z a c d : Nat) : Nat :=
  needFast (liveScale q D k x y z p h) (value h k x y z a c d)

theorem cell_eq (h : Bool) (k x y z a c d : Nat) :
    cell q D p value h k x y z a c d = need (liveScale q D k x y z p h) (value h k x y z a c d) :=
  needFast_eq _ _

/-- The `z` loop with a running unshifted numerator: at `z` the scale is `acc <<< (24 * (q-k-x-y-z))` with
`acc = prefix * p g 3 ^ z`, and each step multiplies `acc` by `p g 3`, so no power is recomputed. -/
def zRun (h : Bool) (k x y a c d : Nat) : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | z, acc, n+1 =>
    max (if d < rangeSize z then needFast (acc <<< (24 * (q-k-x-y-z))) (value h k x y z a c d) else 0)
      (zRun h k x y a c d (z+1) (acc * p (3*h.toNat + min k 2) 3) n)

/-- On the boundary `q = k + x + y` the `z` range is the single value `z = 0` (and `rangeSize 0 = 1`), so only the label
`d = 0` carries the single cell and every other label is zero; off the boundary the incremental `z` loop. -/
def mZ (h : Bool) (k x y a c d : Nat) : Nat :=
  if q = k + x + y then (if d = 0 then needFast (scalePrefix D k x y p h) (value h k x y 0 a c d) else 0)
  else zRun q p value h k x y a c d 0 (scalePrefix D k x y p h) (q-k-x-y+1)

theorem zRun_eq_gen (h : Bool) (k x y a c d : Nat) : ∀ n z acc,
    acc = scalePrefix D k x y p h * p (3*h.toNat + min k 2) 3 ^ z →
    zRun q p value h k x y a c d z acc n =
      maxTo (fun j => if d < rangeSize (z+j) then cell q D p value h k x y (z+j) a c d else 0) n := by
  intro n
  induction n with
  | zero => intro z acc _; rfl
  | succ n ih =>
    intro z acc hacc
    have hacc' : acc * p (3*h.toNat + min k 2) 3 =
        scalePrefix D k x y p h * p (3*h.toNat + min k 2) 3 ^ (z+1) := by
      rw [hacc, Nat.pow_succ, Nat.mul_assoc]
    have hF : (fun j => if d < rangeSize (z+(j+1)) then cell q D p value h k x y (z+(j+1)) a c d else 0) =
        (fun j => if d < rangeSize (z+1+j) then cell q D p value h k x y (z+1+j) a c d else 0) := by
      funext j
      rw [show z+(j+1) = z+1+j by omega]
    rw [maxTo_cons, hF, ← ih (z+1) _ hacc']
    show max _ _ = max _ _
    congr 1
    subst hacc
    rfl

theorem zRun_eq (h : Bool) (k x y a c d n : Nat) :
    zRun q p value h k x y a c d 0 (scalePrefix D k x y p h) n =
      maxTo (fun z => if d < rangeSize z then cell q D p value h k x y z a c d else 0) n := by
  rw [zRun_eq_gen q D p value h k x y a c d n 0 _ (by rw [Nat.pow_zero, Nat.mul_one])]
  simp only [Nat.zero_add]

theorem ite_le_mZ (h : Bool) (k x y z a c d : Nat) (hz : z < q-k-x-y+1) :
    (if d < rangeSize z then cell q D p value h k x y z a c d else 0) ≤ mZ q D p value h k x y a c d := by
  by_cases hd : d < rangeSize z
  · unfold mZ
    by_cases hq : q = k + x + y
    · have z0 : z = 0 := by omega
      subst z0
      have r0 : rangeSize 0 = 1 := by decide
      have d0 : d = 0 := by omega
      rw [if_pos hq, if_pos d0, if_pos hd]
      unfold cell
      rw [liveScale_boundary q D k x y p h hq]
      exact Nat.le_refl _
    · rw [if_neg hq, zRun_eq]
      exact le_maxTo (fun z => if d < rangeSize z then cell q D p value h k x y z a c d else 0)
        z (q-k-x-y+1) hz
  · rw [if_neg hd]
    exact Nat.zero_le _

def mY (h : Bool) (k x a c d : Nat) : Nat :=
  maxTo (fun y => if c < rangeSize y then mZ q D p value h k x y a c d else 0) (q-k-x+1)

def mX (h : Bool) (k a c d : Nat) : Nat :=
  maxTo (fun x => if a < rangeSize x then mY q D p value h k x a c d else 0) (q+1-k)

/-- Classes `m = 0` and `m = 1` of `min k 2` have the single solution `k = m`, so they read `mX` there directly (guard
`m <= q`); only class 2 maximizes over `k`. -/
def mK (h : Bool) (m a c d : Nat) : Nat :=
  if m < 2 then (if m ≤ q then mX q D p value h m a c d else 0)
  else maxTo (fun k => if min k 2 = m then mX q D p value h k a c d else 0) (q+1)

/-- The computed tag row of the last stage: decode the index, then take the maximum over `k, x, y, z`. -/
def fitRow (idx : Nat) : Nat :=
  mK q D p value ((idx/64/3) == 1) ((idx/64)%3) ((idx%64)/16) ((idx%16)/4) (idx%4)

theorem mX_le_mK (h : Bool) (k a c d : Nat) (hk : k < q+1) :
    mX q D p value h k a c d ≤ mK q D p value h (min k 2) a c d := by
  unfold mK
  by_cases hm : min k 2 < 2
  · have e : min k 2 = k := by omega
    rw [if_pos hm, e, if_pos (by omega)]
    exact Nat.le_refl _
  · rw [if_neg hm]
    have s6 : mX q D p value h k a c d ≤
        (if min k 2 = min k 2 then mX q D p value h k a c d else 0) := le_ite_of _ rfl _
    have s7 := le_maxTo (fun k' => if min k' 2 = min k 2 then mX q D p value h k' a c d else 0)
      k (q+1) hk
    exact Nat.le_trans s6 s7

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
  have s0 : need (liveScale q D k x y z p h) (value h k x y z a c d) ≤
      (if d < rangeSize z then cell q D p value h k x y z a c d else 0) := by
    rw [if_pos hd, cell_eq]
    exact Nat.le_refl _
  have s1 := ite_le_mZ q D p value h k x y z a c d hz
  have s2 : mZ q D p value h k x y a c d ≤
      (if c < rangeSize y then mZ q D p value h k x y a c d else 0) := le_ite_of _ hc _
  have s3 := le_maxTo (fun y => if c < rangeSize y then mZ q D p value h k x y a c d else 0)
    y (q-k-x+1) hy
  have s4 : mY q D p value h k x a c d ≤
      (if a < rangeSize x then mY q D p value h k x a c d else 0) := le_ite_of _ ha _
  have s5 := le_maxTo (fun x => if a < rangeSize x then mY q D p value h k x a c d else 0)
    x (q+1-k) hx
  unfold fitRow
  rw [d1, d2, d3, d4, d5, hb]
  exact Nat.le_trans s0 (Nat.le_trans s1 (Nat.le_trans s2 (Nat.le_trans s3 (Nat.le_trans s4
    (Nat.le_trans s5 (mX_le_mK q D p value h k a c d hk))))))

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

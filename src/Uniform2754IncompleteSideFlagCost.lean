import Uniform2754IncompleteSideFlagMix
import Uniform2754IncompleteSideBatchCost

namespace Uniform2754.SideEval.Wide.Four
open Alias29.Radix
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

structure Spec where
  last : ℕ
  L : ℕ
  h : ℕ
  p : ℕ
  cap : ℕ
  age : ℕ
  top : ℕ

namespace Spec
variable (s : Spec)

def batch : Batch :=
  ⟨s.last,s.L,s.h,s.p,128,78,40,76,4,s.top,fun _ => s.cap,fun _ => s.age⟩

def n := s.last+1

structure Valid : Prop where
  grid : s.batch.Grid
  price : 7 ≤ s.p

def fixed := (s.p*2^23+999)/1000

def direction (b : ℕ) := if b/2 < 512 then 1 else 2

def multiplier (b : ℕ) :=
  let d := min (b/2) (1024-b/2)
  let den := s.p * max 24 (2^(1+Nat.log2 (2*d+1)))
  if (decode b).1 = 10 ∧ d < 512 then (1000*2^17+den-1)/den else 0

def cost (b v : ℕ) :=
  let j := (decode b).1
  if j < s.age then 0 else
    let z := s.fixed*v + 4096*s.batch.weighted v j
    roundUp 128 ((s.n-b)*4) 88 40 (liftPrice (direction b) s.n (s.multiplier b) z)

def baseValue (b v i : ℕ) :=
  let j := (decode b).1
  let x := (decode b).2
  s.fixed * digit 128 i v + 4096 * (digit 128 i v * units s.L j x s.h 4 (fun _ => s.cap) i)

def value (b v i : ℕ) :=
  if (decode b).1 < s.age then 0 else
    rounded (direction b) (s.multiplier b) (s.baseValue b v) i

variable {s} {b v : ℕ}

theorem multiplierLe (g : s.Valid) (b : ℕ) : s.multiplier b ≤ 2^20 := by
  unfold multiplier
  dsimp only
  split
  · have le (x : ℕ) : 168 ≤ s.p * max 24 x :=
      Nat.mul_le_mul g.price (le_max_left 24 x)
    have := le (2^(1+Nat.log2 (2*min (b/2) (1024-b/2)+1)))
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega
  exact Nat.zero_le _

theorem baseSmall (g : s.Valid) (ok : s.batch.fits b v = true) (i : ℕ) :
    s.baseValue b v i < 2^106 := by
  have bound : digit 128 i v < 2^78 :=
    ((guardIff (by decide : 0 < 128) (by decide : 78 ≤ 128)).mp
      (show guard 128 ((s.n-b)*4) 78 v = true from ok)).2 i
  have lim : s.fixed ≤ 2^23 := by
    have price : s.p ≤ 12 := g.grid.price
    unfold fixed
    omega
  have unitsLim : units s.L (decode b).1 (decode b).2 s.h 4 (fun _ => s.cap) i < 32768 :=
    Batch.unitSize g.grid _ _ _ (Batch.decodeAge _)
  have h := Nat.mul_le_mul lim bound.le
  have k := Nat.mul_le_mul bound.le unitsLim.le
  unfold baseValue
  dsimp only
  omega

theorem costEq (g : s.Valid) (ok : s.batch.fits b v = true) :
    s.cost b v = vec 128 ((s.n-b)*4) (s.value b v) := by
  unfold cost value
  dsimp only
  split
  · simp [vec,encode]
  have big := ((guardIff (by decide : 0 < 128) (by decide : 78 ≤ 128)).mp
    (show guard 128 ((s.n-b)*4) 78 v = true from ok)).1
  have eq : s.fixed*v + 4096*s.batch.weighted v (decode b).1 =
      vec 128 ((s.n-b)*4) (s.baseValue b v) := by
    rw [Batch.productAt g.grid ok _ (decode b).2 (Batch.decodeAge _)]
    have e := (vecDigit 128 ((s.n-b)*4) v).trans (Nat.mod_eq_of_lt big)
    conv_lhs => lhs; rhs; rw [←e]
    change _ + 4096*vec 128 ((s.n-b)*4) _ = _
    rw [times,times,plus]
    rfl
  rw [eq]
  exact liftPriceEq (by unfold direction; split <;> simp) (Nat.sub_le _ _)
    (multiplierLe g b) (fun i _ => baseSmall g ok i)

theorem valueLt (g : s.Valid) (ok : s.batch.fits b v = true) (i : ℕ)
    (hi : i < (s.n-b)*4) : s.value b v i < 2^88 := by
  unfold value
  split
  · decide
  exact roundedSize (multiplierLe g b) (fun j _ => baseSmall g ok j) i hi

theorem bounded (g : s.Valid) (ok : s.batch.fits b v = true) :
    Below 128 (2^88) (s.cost b v) := by
  rw [costEq g ok]
  exact vecBelow (by decide) (valueLt g ok)

#print axioms bounded
end Spec
end Uniform2754.SideEval.Wide.Four

import Mathlib.Data.Nat.Basic

namespace Uniform2752DonorScale
set_option autoImplicit false

def roundUp (n d : Nat) := (n+d-1)/d

theorem preserve (g S a f y : Nat) (hS : 0 < S)
    (orig : roundUp (g*a) S = y) (lo : a ≤ f) (hi : g*f ≤ y*S) :
    roundUp (g*f) S = y := by
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hS).mpr
    rw [Nat.succ_mul]
    omega
  · rw [← orig]
    unfold roundUp
    apply Nat.div_le_div_right
    have := Nat.mul_le_mul_left g lo
    omega

theorem interval (g S f y : Nat) (hS : 0 < S)
    (lo : y*S < g*f+S) (hi : g*f ≤ y*S) :
    roundUp (g*f) S = y := by
  unfold roundUp
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hS).mpr
    rw [Nat.succ_mul]
    omega
  · apply (Nat.le_div_iff_mul_le hS).mpr
    omega

def offset (j : Nat) (b : Bool) :=
  let start := fun n k : Nat => n*k-n*(n-1)/2
  if j < 4 then start j 35
  else 134+2*start (j-4) 31+b.toNat*(35-j)

def field (P : Nat → Nat) (fees scales j t i : Nat) : Nat :=
  if t = j then 0
  else if t < j then
    if i ≥ 2 then 0 else if P t > 0 then 2^24
    else if i = 1 ∧ P (t+1) > 0 then 2^25 else 0
  else if i < 2 then
    roundUp (max 32 (P (t+i)) * 2^97) ((fees >>> (89*t)) % 2^89)
  else
    let k := i-2
    let p := if k = 0 then P (t+9) else max (P (t+9-k)) (P (t+10-k))
    let g := max 32 p * ([1,2,4,8,17,42,76,250][k]?.getD 0)
    let f := (scales >>> (27*(t-j-1))) % 2^27
    roundUp (g*f) (2^20)

def word (P : Nat → Nat) (fees payload e j : Nat) (b : Bool) : Nat :=
  let k := [1,2,3,4,5,8,13,20,33].idxOf e
  if k ≥ 9 ∨ 36 ≤ j ∨ (j < 4 ∧ b = true) then 0 else
    let scales := payload >>> (27*(1126*k+offset j b))
    (List.range 360).foldr (fun n acc =>
      field P fees scales j (n/10) (n%10) + (acc <<< 26)) 0

#print axioms preserve
#print axioms interval
end Uniform2752DonorScale

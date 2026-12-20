import Uniform2754HighSourceOrderedEventOrdDateSlice
/-!
The geometry inputs of `sliceStep_K0_local` (rabatelr-1), on every path and at every date.

The chain's root is `rt a = step (path a) (!bit a)` (`Uniform2754HighSourceOrderedEventGeo`), the root of
date `a + 1`. The root kids of date `a + 2` are its two kids `rootKids a`. With `p = cc (rt a)` and the child
root `t = cc (rt (a + 1))`:
* `rootKids_image` : `(rootKids a).image cc = Date.pair (2 * p - 2)`.
* `aligned_rt` : `Date.Aligned (2 * p - 2) t`, from `hp` alone (no bit pattern is needed).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
noncomputable section
local notation "C" => ZMod 2049

/-- The root kids of date `a + 2`: the two kids of the root `rt a` of date `a + 1`. -/
def rootKids (path : ℕ → Site) (bit : ℕ → Bool) (a : ℕ) : Finset Site :=
  {step (rt path bit a) false, step (rt path bit a) true}

/-- The two kids of a site `x` sit at `cc = 2 cc x - 2, 2 cc x`. -/
theorem kids_image_cc (x : Site) :
    ({step x false, step x true} : Finset Site).image cc = Date.pair (2 * cc x - 2) := by
  have h0 : cc (step x false) = 2 * cc x - 2 + 2 := by rw [cc_step]; simp
  have h1 : cc (step x true) = 2 * cc x - 2 := by rw [cc_step]; simp
  rw [image_insert, image_singleton, h0, h1, Date.pair, pair_comm]

/-- The pair fact of `sliceStep_K0_local` at every date and on every path, with `p = cc (rt a)`. -/
theorem rootKids_image (path : ℕ → Site) (bit : ℕ → Bool) (a : ℕ) :
    (rootKids path bit a).image cc = Date.pair (2 * cc (rt path bit a) - 2) :=
  kids_image_cc _

theorem rootKids_sub (path : ℕ → Site) (bit : ℕ → Bool) (a : ℕ) :
    (rootKids path bit a).image cc ⊆ Date.pair (2 * cc (rt path bit a) - 2) :=
  (rootKids_image path bit a).le

theorem aligned_of {x t : C} (i : ℕ) (hi : 1017 ≤ i) (hi' : i + 3 ≤ 1032) (h : t + 1023 = x + i) :
    Date.Aligned x t := by
  refine ⟨⟨i, hi, by omega, h⟩, ⟨i + 1, by omega, by omega, ?_⟩,
    ⟨i + 2, by omega, by omega, ?_⟩, ⟨i + 3, by omega, by omega, ?_⟩⟩ <;>
  · push_cast
    linear_combination h

/-- `cc (rt (a + 1)) - 2 cc (rt a) = 2 + 2 bit (a + 1) - 8 bit a`. -/
theorem rt_succ_cc (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (a : ℕ) : cc (rt path bit (a + 1)) =
      2 * cc (rt path bit a) + 2 + 2 * ((bit (a + 1)).toNat : C) - 8 * ((bit a).toNat : C) := by
  unfold rt
  rw [cc_step, hp, cc_step, cc_step]
  cases bit a <;> cases bit (a + 1) <;> simp <;> ring

/-- The alignment fact of `sliceStep_K0_local` at every date and on every path: the parent
`p = cc (rt a)` of the root kids of date `a + 2` and the child root `t = cc (rt (a + 1))`.
The offset `(t + 1023) - (2 p - 2)` is `1027`, `1029`, `1019` or `1021` by the bits `bit a`, `bit (a + 1)`. -/
theorem aligned_rt (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (a : ℕ) : Date.Aligned (2 * cc (rt path bit a) - 2) (cc (rt path bit (a + 1))) := by
  have h := rt_succ_cc path bit hp a
  cases hb : bit a <;> cases hb' : bit (a + 1) <;> rw [hb, hb'] at h <;> simp at h
  · exact aligned_of 1027 (by norm_num) (by norm_num) (by rw [h]; push_cast; ring)
  · exact aligned_of 1029 (by norm_num) (by norm_num) (by rw [h]; push_cast; ring)
  · exact aligned_of 1019 (by norm_num) (by norm_num) (by rw [h]; push_cast; ring)
  · exact aligned_of 1021 (by norm_num) (by norm_num) (by rw [h]; push_cast; ring)

/-! ### The per-date values in the date-`a + 2` line (`cc` minus `cc (path (a + 2))`)

These are the coordinates of amine's `Uniform2754BackgroundData.csv` (columns `p` and `At`). -/

/-- The parent of the root kids of date `a + 2`, relative to the path: `4 bit a - 2 + bit (a + 1)`. -/
def relPar (bit : ℕ → Bool) (a : ℕ) : ℤ := 4 * (bit a).toNat - 2 + (bit (a + 1)).toNat

/-- The child root of date `a + 2`, relative to the path: `4 bit (a + 1) - 2`. -/
def relWin (bit : ℕ → Bool) (a : ℕ) : ℤ := 4 * (bit (a + 1)).toNat - 2

theorem relPar_eq (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (a : ℕ) : 2 * cc (rt path bit a) - cc (path (a + 2)) = 2 * ((relPar bit a : ℤ) : C) := by
  unfold rt relPar
  rw [hp (a + 1), cc_step, cc_step, hp, cc_step]
  cases bit a <;> cases bit (a + 1) <;> simp <;> ring

theorem relWin_eq (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (a : ℕ) : cc (rt path bit (a + 1)) - cc (path (a + 2)) = ((relWin bit a : ℤ) : C) := by
  unfold rt relWin
  rw [hp (a + 1), cc_step, cc_step]
  cases bit (a + 1) <;> simp

/-- amine's hill path (`HILL` in `Uniform2754OrderedForestMoments.py`, commit 10a6a044b). -/
def hillBits : List ℕ := [0,0,0,1,0,0,1,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,0,0,1,0,0,1,1,0,1,0,1,1,0,1,1,0,0,0,
  0,0,0,0,1,0,0]

def hillBit (i : ℕ) : Bool := hillBits.getD i 0 == 1

/-- The worst path: eight zeros, then ones. -/
def worstBit (i : ℕ) : Bool := decide (8 ≤ i)

/-- Dates `s = 10 .. 40` (`a = s - 1`, entry `s - 10`): hill has four shapes, `p ∈ {2, -1, -2, 3}`.
It alternates `2, -1` only for `s = 10 .. 18`. -/
theorem hill_relPar : (List.range 31).map (fun j => relPar hillBit (j + 9)) =
    [2,-1,2,-1,2,-1,2,-1,2,-2,-2,-2,-2,-2,-1,2,-2,-1,3,2,-1,2,-1,3,2,-1,3,2,-2,-2,-2] := by decide

theorem hill_relWin : (List.range 31).map (fun j => relWin hillBit (j + 9)) =
    [-2,2,-2,2,-2,2,-2,2,-2,-2,-2,-2,-2,-2,2,-2,-2,2,2,-2,2,-2,2,2,-2,2,2,-2,-2,-2,-2] := by decide

/-- Dates `s = 10 .. 40` on worst: `p = 3`, child root `2`. -/
theorem worst_rel (j : Fin 31) : relPar worstBit (j + 9) = 3 ∧ relWin worstBit (j + 9) = 2 := by
  revert j; decide

#print axioms rootKids_image
#print axioms rootKids_sub
#print axioms aligned_rt
#print axioms relPar_eq
#print axioms relWin_eq
#print axioms hill_relPar
#print axioms hill_relWin
#print axioms worst_rel
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

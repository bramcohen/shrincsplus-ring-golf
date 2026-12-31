import Uniform2754ChainDetailed
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
def Supported (q j : ℕ) (s : Mix.State) : Prop :=
 j ≤ 11 ∧ s.k ≤ min q 8 ∧ Mix.count s ≤ min q 9 ∧
 (if j = 0 then 1 ≤ s.k ∧ s.x = 0 ∧ s.y = 0 ∧ s.h = 0 ∧ s.w = 0
  else if j = 1 then s.h = 0 ∧ s.w = 0
  else if j = 2 then s.w = 0
  else if j = 3 ∨ j = 11 then True
  else s.w = 0 ∨ s.w = min q 9 - s.k - s.x - s.y - s.h)
theorem Supported.count_le {q j : ℕ} {s : Mix.State} (h : Supported q j s) : Mix.count s ≤ min q 9 := h.2.2.1
theorem Supported.k_le {q j : ℕ} {s : Mix.State} (h : Supported q j s) : s.k ≤ min q 8 := h.2.1
variable {H : Type} [Fintype H] [DecidableEq H]
def rho : ℚ := 40/39
def cl (r : ℕ) (d : ℤ) : ℕ := if r = 0 then 0 else (min 48 (max 0 ((r:ℤ)+d))).toNat
theorem cl_zero (d : ℤ) : cl 0 d = 0 := if_pos rfl
theorem cl_le (r : ℕ) (d : ℤ) : cl r d ≤ 48 := by
 unfold cl
 split <;> omega
theorem cl_mono (r : ℕ) {d d' : ℤ} (h : d ≤ d') : cl r d ≤ cl r d' := by
 unfold cl
 split <;> omega
def AntiLane (V : Page) : Prop := ∀ j s r, r < 48 → V j s (r+1) ≤ V j s r
structure Item where
 wt : ℚ
 shift : ℕ
 succ : List (Mix.State × (ℕ → ℚ))
def laneMix (V : Page) (j : ℕ) (s : Mix.State) (r shift : ℕ) (E : ℕ → ℚ) : ℚ :=
 E 0 * V j s 0 + ∑ ν ∈ Finset.range 20, E (ν+1) * V j s (cl r (((ν:ℤ)+1) - 5 + (shift:ℤ)))
def Item.value (V : Page) (j r : ℕ) (it : Item) : ℚ :=
 it.wt * (it.succ.map fun p => laneMix V j p.1 r it.shift p.2).sum
def stepSum (V : Page) (j r : ℕ) (payment : ℚ) (items : List Item) : ℚ :=
 payment + (items.map (Item.value V j r)).sum
def StepHolds (V : Page) (j : ℕ) (s : Mix.State) (r : ℕ) (payment : ℚ) (items : List Item) : Prop :=
 stepSum V (j+1) r payment items ≤ 2^68 * V j s r
#print axioms cl_le
#print axioms cl_mono
end
end Uniform2754.ChainDetailed.Product

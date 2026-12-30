import Uniform2754LatePrefixRound
import Mathlib

/-! One rounding charge per possible outgoing edge, with its pending
multiplier. Zero input difference requires no rounding allowance. -/
namespace Uniform2752.Heavy.Final
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
noncomputable section
set_option autoImplicit false

theorem round_mono (a u v d : ℕ) (h : u ≤ v) :
    ceilDiv (a*u) d ≤ ceilDiv (a*v) d :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left a h) d) 1)

theorem round_diff (a u v d : ℕ) (hd : 0 < d) :
    (ceilDiv (a*v) d : ℚ) - ceilDiv (a*u) d ≤
      (a : ℚ) / d * ((v : ℚ) - u) + 1 := by
  have hi : (ceilDiv (a*v) d : ℚ) * d < (a : ℚ) * v + d := by
    exact_mod_cast (ceilDiv_spec (a*v) hd).2
  have lo : (a : ℚ)*u ≤ (ceilDiv (a*u) d : ℚ)*d := by
    exact_mod_cast (ceilDiv_spec (a*u) hd).1
  have pos : (0 : ℚ) < d := by exact_mod_cast hd
  rw [div_mul_eq_mul_div,div_add_one (by positivity : (d : ℚ) ≠ 0),le_div_iff₀ pos]
  linarith

structure Edge where
  num : ℕ
  den : ℕ
  pos : 0 < den
  pending : Bool

def Edge.weight (e : Edge) : ℚ := if e.pending then 5 else 1
def Edge.rate (e : Edge) : ℚ := e.weight * ((e.num : ℚ) / e.den)
def Edge.cost (e : Edge) (x : ℕ) : ℚ := e.weight * ceilDiv (e.num*x) e.den

theorem edge_diff (e : Edge) (u v : ℕ) :
    e.cost v - e.cost u ≤ e.rate * ((v : ℚ) - u) + 5 := by
  have h := round_diff e.num u v e.den e.pos
  unfold Edge.cost Edge.rate Edge.weight
  split <;> linarith

theorem source_diff (edges : List Edge) (u v : ℕ) (h : u ≤ v)
    (g : ℚ) (cap : (edges.map Edge.rate).sum ≤ g) :
    (edges.map (fun e => e.cost v - e.cost u)).sum ≤
      g * ((v : ℚ) - u) + 5 * edges.length := by
  have step : (edges.map (fun e => e.cost v - e.cost u)).sum ≤
      (edges.map Edge.rate).sum * ((v : ℚ) - u) + 5 * edges.length := by
    clear cap
    induction edges with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith [edge_diff e u v]
  exact step.trans (add_le_add_left (mul_le_mul_of_nonneg_right cap
    (sub_nonneg.mpr (by exact_mod_cast h))) _)

#print axioms round_mono
#print axioms round_diff
#print axioms edge_diff
#print axioms source_diff
end
end Uniform2752.Heavy.Final

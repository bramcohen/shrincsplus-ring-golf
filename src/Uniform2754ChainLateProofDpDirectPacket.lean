import Uniform2754ChainLateProofDpDirectProduct
namespace Uniform2754.DirectKernel
open Finset Alias29.PairLite Alias29.FastRows

/-- The mask refers to whole columns, one bit per continuation. -/
structure Packet where
  mask : ℕ
  data : ℕ

def Packet.rates (r : Packet) (s m n : ℕ) (f : Matrix) : Prop :=
  r.data = forward (s*m) (fun j => backward s (fun e => f e j) m) n ∧
  ∀ j < n, ∀ e < m, f e j ≠ 0 → r.mask.testBit j = true

def Packet.covers (g : Packet) (b n : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ j < n, g.mask.testBit j = true → slice b j g.data = v j

def unpackValues (b : ℕ) (g : Packet) (j : ℕ) := slice b j g.data

/-- The bank and the continuation page are prepared independently.
The hot path only checks inclusion of the support masks. -/
def applyPacket (b s m n : ℕ) (r g : Packet) : Option ℕ :=
  if g.mask &&& r.mask == r.mask then
    let x := backward (s*m) (unpackValues b g) n
    some (slice (s*m) (n-1) (x*r.data))
  else none

theorem unpackValues_le (b n : ℕ) (g : Packet) :
    acc (unpackValues b g) n ≤ n * 2^b := by
  rw [seriesAcc]
  calc
    _ ≤ ∑ _j ∈ range n, 2^b := by
      refine sum_le_sum fun j _ => ?_
      rw [unpackValues, slice, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.le_of_lt (Nat.mod_lt _ (by positivity))
    _ = _ := by simp

theorem applyPacket_eq {b s m n : ℕ} {r g : Packet} {f : Matrix} {v : ℕ → ℕ}
    (hn : 0 < n) (left : r.rates s m n f) (right : g.covers b n v)
    (room : sumRows m n f * (n * 2^b) < 2^s)
    {z : ℕ} (ok : applyPacket b s m n r g = some z) (e : ℕ) (he : e < m) :
    slice s e z = ∑ j ∈ range n, f e j * v j := by
  have small : sumRows m n f * acc (unpackValues b g) n < 2^s :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (unpackValues_le b n g)) room
  unfold applyPacket at ok
  split at ok
  · rename_i hmask
    rw [beq_iff_eq] at hmask
    rw [left.1] at ok
    have eq : product s m n f (unpackValues b g) = z := Option.some.inj ok
    rw [← eq, product_digit hn small e he]
    refine sum_congr rfl fun j hj => ?_
    by_cases h : f e j = 0
    · simp [h]
    have t := congrArg (fun x : ℕ => x.testBit j) hmask
    have rj := left.2 j (mem_range.mp hj) e he h
    simp only [Nat.testBit_and, rj, Bool.and_true] at t
    exact congrArg (f e j * ·) (right j (mem_range.mp hj) t)
  contradiction

#print axioms applyPacket_eq
end Uniform2754.DirectKernel

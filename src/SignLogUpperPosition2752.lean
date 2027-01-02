import SignLogUpperValues2752

/-! Heap index, horizontal position and height. See SignLogUpperHeap2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open Signer.Scan.Attached (Layer)
open LowerFrames (w count choose)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom)
open Alias29.Shortage (Ans)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 600

open LowerFrames (position origin level)

def height (l : Layer) := choose l 9 10 9

theorem height_bounds (l : Layer) : 9 ≤ height l ∧ height l ≤ 10 := by
  cases l <;> decide

theorem doubled (b : ℕ) (hb : b ≤ 1024) : w b <<< (1 : ℕ) = w (b*2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,w,w,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : b < 2^64)]

theorem spread (l : Layer) (b : ℕ) (hb : b ≤ 1024) (u : Word)
    (base : position l b = (w b,u)) (j : ℕ) (lo : b ≤ j) (hi : j < b*2) :
    position l j = (w b,u) := by
  induction lo with
  | refl => exact base
  | @step j lo ih =>
    have ne : w (j+1) ≠ w (b*2) := by
      intro eq
      have H := congrArg BitVec.toNat eq
      simp only [w, BitVec.toNat_ofNat] at H
      omega
    rw [position, ih (by omega)]
    dsimp only
    rw [doubled b hb, if_neg ne]

theorem next_level (l : Layer) (b n : ℕ) (pos : 0 < b) (hb : b ≤ 1024)
    (base : position l b = (w b,w (n+1))) :
    position l (b*2) = (w (b*2),w n) := by
  have last := spread l b hb _ base (b*2-1) (by omega) (by omega)
  have step : w (n+1) + (-1#64) = w n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,show (-1#64).toNat = 2^64-1 from rfl]
    simp only [w,BitVec.toNat_ofNat]
    omega
  have eq : b*2-1+1 = b*2 := by omega
  conv => lhs; rw [← eq,position,last]
  dsimp only
  rw [eq,doubled b hb,if_pos rfl,step]

theorem first_position (l : Layer) (d : ℕ) (hd : d < height l) :
    position l (2^d) = (w (2^d),w (height l-1-d)) := by
  have bound := (height_bounds l).2
  induction d with
  | zero => cases l <;> rfl
  | succ d ih =>
    have prev := ih (by omega)
    have hb : 2^d ≤ 1024 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 10)
    rw [show height l-1-d = height l-1-(d+1)+1 by omega] at prev
    rw [Nat.pow_succ]
    exact next_level l _ _ (Nat.two_pow_pos _) hb prev

theorem row_position (l : Layer) (d j : ℕ) (hd : d < height l)
    (lo : 2^d ≤ j) (hi : j < 2^(d+1)) :
    origin l j = w (2^d) ∧ level l j = w (height l-1-d) := by
  have bound := (height_bounds l).2
  have hb : 2^d ≤ 1024 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 10)
  rw [Nat.pow_succ] at hi
  rw [origin,level,spread l _ hb _ (first_position l d hd) j lo hi]
  exact ⟨rfl,rfl⟩

#print axioms height_bounds
#print axioms doubled
#print axioms spread
#print axioms next_level
#print axioms first_position
#print axioms row_position
end Alias29.U2752.LogHeap.Logical.Upper

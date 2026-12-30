import HeavyPackedClose2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Packed.Triangle

def place (c r : ℕ) := 24 - (6*c+5*r)

def input (i : ℕ) :=
  let t := (24-i)/5
  let c := (24-i)%5
  if c ≤ t then num44 c (t-c) else 0

theorem input_eq {c r : ℕ} (h : c+r ≤ 4) : input (place c r) = num44 c r := by
  have a : (24-place c r)/5 = c+r := by unfold place; omega
  have b : (24-place c r)%5 = c := by unfold place; omega
  simp [input,a,b]

theorem input_le (i : ℕ) : input i ≤ 2^57 := by
  simp only [input]
  split
  · exact num44_bound _ _
  · exact Nat.zero_le _

theorem low {B i : ℕ} (x : ℕ) (h : i < 25) :
    digit B (x % B^25) i = digit B x i := by
  have d : B^i * B ∣ B^25 := by
    rw [← pow_succ]
    exact pow_dvd_pow B h
  unfold digit
  rw [← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ d,Nat.mod_mul_right_div_self]

theorem clipped {B u x : ℕ} (pos : 0 < B) (bound : Bounded B x u) :
    Bounded B (x % B^25) u := by
  intro i
  by_cases h : i < 25
  · rw [low x h]
    exact bound i
  have lt := (Nat.mod_lt x (show 0 < B^25 by positivity)).trans_le
    (Nat.pow_le_pow_right pos (not_lt.mp h))
  simp [digit,Nat.div_eq_of_lt lt]

def advance (B : ℕ) (m : Mix) (x : ℕ) :=
  m.combine x (B^5*x) (B^6*x) % B^25

theorem advance_spec {B u x : ℕ} {m : Mix} (pos : 0 < B) (h : m.small)
    (old : Bounded B x u) (fit : u*4096 < B) :
    Bounded B (advance B m x) (u*4096) ∧
      ∀ i < 25, digit B (advance B m x) i =
        m.combine (digit B x i) (if 5 ≤ i then digit B x (i-5) else 0)
          (if 6 ≤ i then digit B x (i-6) else 0) := by
  have le (i : ℕ) := Mix.combine_bound h (old i)
    (bounded_shift pos old 5 i) (bounded_shift pos old 6 i)
  have eq := m.combine_digit pos x (B^5*x) (B^6*x) (fun i => (le i).trans_lt fit)
  constructor
  · apply clipped pos
    intro i
    rw [eq]
    exact le i
  intro i hi
  rw [advance,low _ hi,eq,digit_shift pos,digit_shift pos]

#print axioms input_eq
#print axioms input_le
#print axioms low
#print axioms clipped
#print axioms advance_spec
end Packed.Triangle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

import VerifierFixedStep

/-! Bound both counters by following the largest 203-byte dividend.
Taking a trim can cost two extra cycles on the very step when a span
becomes shorter, before its next division benefits from fewer limbs. -/
namespace Alias29.U2752.Verifier.FixedLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Combine (slot fixedWidth)
open FirstDivide (Active nextIndex instructions cycles)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 25000
open FirstDivide (trimCost highWord lastIndex)

structure Bill where
  q : Nat
  top : Nat
  tested : Nat
  steps : Nat
  price : Nat

def Bill.add (b : Bill) (i : Nat) : Bill :=
  let q := b.q / radix i
  ⟨q, nextIndex b.top q, highWord b.top q, b.steps + (instructions b.top q + tail i),
    b.price + (cycles b.top q + tail i)⟩

def bill (n : Nat) : Bill :=
  (List.range n).foldl Bill.add ⟨2^1624-1, 50, 0, 0, 0⟩

theorem bill_succ (i : Nat) : bill (i+1) = (bill i).add i := by
  rw [bill, List.range_succ, List.foldl_append]; rfl

theorem total :
    (bill 143).top = 18 ∧ (bill 143).steps = 51880 ∧ (bill 143).price = 82480 ∧
    (bill 143).tested = 0 := by
  decide +kernel

private theorem top_pos (i : Nat) (h : i < 143) : 0 < (bill i).top := by
  have mono : Antitone (fun j => (bill j).top) := by
    apply antitone_nat_of_succ_le
    intro j
    rw [bill_succ]
    simp only [Bill.add, nextIndex, lastIndex]
    split <;> omega
  exact lt_of_lt_of_le (by rw [total.1]; decide : 0 < (bill 143).top) (mono h.le)

def extra (m u tested : Nat) := if m < u ∧ tested ≠ 0 then 2 else 0

private theorem compare_step {m u q x : Nat} (prev : Nat) (le : m ≤ u) (pos : 0 < u) (small : q ≤ x) :
    nextIndex m q ≤ nextIndex u x ∧
    extra m u prev + instructions m q ≤ instructions u x + extra (nextIndex m q) (nextIndex u x) (highWord u x) ∧
    extra m u prev + cycles m q ≤ cycles u x + extra (nextIndex m q) (nextIndex u x) (highWord u x) := by
  rcases le.eq_or_lt with rfl | lt
  · have z : highWord m x = 0 → highWord m q = 0 := by
      intro h
      exact Nat.eq_zero_of_le_zero ((Nat.div_le_div_right small).trans h.le)
    unfold nextIndex lastIndex extra instructions cycles trimCost
    split_ifs <;> omega
  · unfold nextIndex lastIndex extra instructions cycles trimCost
    split_ifs <;> omega

/-- The two-cycle allowance is available only when the actual span
has dropped below the upper span and the upper span did not trim. -/
structure Within (b : Bytes 2752) (i m j c : Nat) : Prop where
  high : dividend b i ≤ (bill i).q
  top : m ≤ (bill i).top
  steps : j ≤ (bill i).steps + extra m (bill i).top (bill i).tested
  price : c ≤ (bill i).price + extra m (bill i).top (bill i).tested

theorem initial (b : Bytes 2752) : Within b 0 50 0 0 := by
  have hi : b.toNat / 256^2549 < 2^1624 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact b.isLt
  refine ⟨?_, le_rfl, le_rfl, le_rfl⟩
  change b.toNat / 256^2549 / 1 ≤ 2^1624-1
  rw [Nat.div_one]
  omega

theorem Within.advance {b : Bytes 2752} {i m j c : Nat} (a : Within b i m j c) (h : i < 143) :
    let q := dividend b (i+1)
    Within b (i+1) (nextIndex m q) (j + (instructions m q + tail i))
      (c + (cycles m q + tail i)) := by
  have small : dividend b (i+1) ≤ (bill i).q / radix i := by
    rw [← FixedLoop.advance]
    exact Nat.div_le_div_right a.high
  obtain ⟨top,steps,price⟩ := compare_step (bill i).tested a.top (top_pos i h) small
  have sj := a.steps
  have sc := a.price
  constructor <;> rw [bill_succ] <;> simp only [Bill.add]
  · exact small
  · exact top
  · omega
  · omega

theorem Within.bound {b : Bytes 2752} {m j c : Nat} (a : Within b 143 m j c) :
    m ≤ 18 ∧ j ≤ 51880 ∧ c ≤ 82480 := by
  obtain ⟨_, top, steps, price⟩ := a
  rw [total.1] at top
  simp only [total.2.1, total.2.2.1, total.2.2.2, extra, ne_eq, not_true_eq_false,
    and_false, if_false, Nat.add_zero] at steps price
  exact ⟨top, steps, price⟩

end Alias29.U2752.Verifier.FixedLoop

import Alias29FieldOps
import Uniform2754ChainLateProofDpDirectGridRead
namespace Uniform2754.DirectKernel
open Finset Alias29.Radix
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000

abbrev Slab := ℕ → ℕ → ℕ

/-- Check all 29 by 29 cells with one high-bit mask. -/
def thin (x : ℕ) :=
  (x >>> 514) &&& repeatWord 544 (2^30-1) 841 = 0

instance (x : ℕ) : Decidable (thin x) := by unfold thin; infer_instance

theorem thin_lt {x j : ℕ} (h : thin x) (hj : j < 841) :
    unpack (2^544) x j < 2^514 := by
  have eq : rescale 544 841 514 x = 0 := by
    rw [rescale,mask,←repeatWord_eq]
    exact h
  have r := rescaleEntry 544 841 514 x j (by decide) hj
  rw [eq,field, Nat.zero_div,Nat.zero_mod] at r
  exact (Nat.div_eq_zero_iff_lt (by decide : 0 < 2^514)).mp r.symm

def Slab.Fits (P : Slab) (d : ℕ) := ∀ e ≤ d, ∀ t < 3, thin (P e t)
instance (P : Slab) (d : ℕ) : Decidable (P.Fits d) := by unfold Slab.Fits; infer_instance

def Slab.triple (P : Slab) (e : ℕ) := P e 0 + P e 1 + P e 2

def Slab.atSum (P : Slab) (e j : ℕ) :=
  unpack (2^544) (P e 0) j + unpack (2^544) (P e 1) j + unpack (2^544) (P e 2) j

variable {P : Slab} {d e j : ℕ}

theorem Slab.three_lt (h : P.Fits d) (he : e ≤ d) (hj : j < 841) :
    P.atSum e j < 3*2^514 := by
  have a := thin_lt (h e he 0 (by decide)) hj
  have b := thin_lt (h e he 1 (by decide)) hj
  have c := thin_lt (h e he 2 (by decide)) hj
  unfold atSum
  omega

theorem Slab.three_eq (h : P.Fits d) (he : e ≤ d) (hj : j < 841) :
    unpack (2^544) (P.triple e) j = P.atSum e j := by
  have small (a : ℕ) (ha : a ≤ j) : P.atSum e a < 2^544 :=
    (three_lt h he (ha.trans_lt hj)).trans (by decide)
  have pair (a : ℕ) (ha : a ≤ j) : unpack (2^544) (P e 0+P e 1) a =
      unpack (2^544) (P e 0) a + unpack (2^544) (P e 1) a := by
    apply addAt
    exact fun k hk => lt_of_le_of_lt (Nat.le_add_right _ _) (small k (hk.trans ha))
  rw [triple,addAt,pair j le_rfl]
  · rfl
  intro a ha
  rw [pair a ha]
  exact small a ha

def Slab.packAll (P : Slab) (d : ℕ) :=
  ∑ e ∈ range (d+1), d.choose e * P.triple e

theorem Slab.read (h : P.Fits d) (hd : d ≤ 28) (hj : j < 841) :
    unpack (2^544) (P.packAll d) j =
      ∑ e ∈ range (d+1), d.choose e * P.atSum e j := by
  have total : (∑ e ∈ range (d+1), d.choose e * (3*2^514)) < 2^544 := by
    rw [←sum_mul,Nat.sum_range_choose]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hd)) (by decide)
  have piece (a : ℕ) (ha : a ≤ j) (e : ℕ) (he : e ∈ range (d+1)) :
      unpack (2^544) (d.choose e * P.triple e) a = d.choose e * P.atSum e a := by
    have le := Nat.le_of_lt_succ (mem_range.mp he)
    rw [scaleAt,three_eq h le (ha.trans_lt hj)]
    intro q hq
    have lim := hq.trans_lt (ha.trans_lt hj)
    rw [three_eq h le lim]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (three_lt h le lim).le) ?_
    exact lt_of_le_of_lt (single_le_sum (f := fun e => d.choose e * (3*2^514))
      (fun _ _ => Nat.zero_le _) he) total
  rw [packAll,sumAt]
  · exact sum_congr rfl (piece j le_rfl)
  intro a ha
  refine lt_of_le_of_lt (sum_le_sum fun e he => ?_) total
  rw [piece a ha e he]
  exact Nat.mul_le_mul_left _ (three_lt h (Nat.le_of_lt_succ (mem_range.mp he)) (ha.trans_lt hj)).le

#print axioms Slab.read
end Uniform2754.DirectKernel

namespace Uniform2754.DirectKernel
open Finset Alias29.Radix
set_option exponentiation.threshold 1024

def binomial (n k : ℕ) := n.factorial / (k.factorial * (n-k).factorial)

def Slab.acc (P : Slab) (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => P.acc d n + binomial d n * P.triple n

theorem Slab.acc_sum (P : Slab) (d n : ℕ) (hn : n ≤ d+1) :
    P.acc d n = ∑ e ∈ range n, d.choose e * P.triple e := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    rw [acc,ih (by omega),sum_range_succ,binomial,Nat.choose_eq_factorial_div_factorial (by omega : n ≤ d)]

theorem Slab.acc_eq (P : Slab) (d : ℕ) : P.acc d (d+1) = P.packAll d :=
  acc_sum P d _ le_rfl

#print axioms Slab.acc_eq
end Uniform2754.DirectKernel

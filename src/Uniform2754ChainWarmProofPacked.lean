import Uniform2754ChainWarmProofForward
import Uniform2754ChainBinsPolynomial
import Uniform2754ChainRimWarmShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

open Reentry.ChainBins.Spill (dot dotMul deg)
open _root_.Uniform2754.Small.Packed (polynomial_limb limb)

theorem prepend (a b : ℕ) (ha : 0 < a) (t n : ℕ) (P : ℕ[X]) (hp : P.natDegree ≤ n)
    (F : ℕ → ℚ) (j : ℕ) :
    dot ((C a+C b*Polynomial.X)^t * P) (t+n) F j =
      (a:ℚ)^t * lift t ((b:ℚ)/a) (fun i => dot P n F i) j := by
  induction t generalizing j with
  | zero => simp [liftZero]
  | succ t ih =>
    have h := natDegree_mul_le_of_le (deg a b t) hp
    rw [pow_succ' (_ + _ : ℕ[X]),mul_assoc,Nat.succ_add,dotMul _ _ _ _ h,ih,ih,liftSucc,pow_succ]
    have z : (a:ℚ) ≠ 0 := by positivity
    field_simp

set_option exponentiation.threshold 2048
def radixRow := 2^416
def packed (a b t c n : ℕ) :=
  (1 + 4*radixRow)^t * ((1 + 2*radixRow)^(c-t) * (a+b*radixRow)^n)

def coeff (a b t c n m : ℕ) := limb radixRow (packed a b t c n) m

def series (a b t c n : ℕ) : ℕ[X] :=
  (C 1+C 4*Polynomial.X)^t * ((C 1+C 2*Polynomial.X)^(c-t)*(C a+C b*Polynomial.X)^n)

theorem coeffEq (a b t c n m : ℕ) (hab : a+b ≤ 4096) (ht : t ≤ c)
    (hc : c ≤ 28) (hn : n ≤ 28) :
    coeff a b t c n m = (series a b t c n).coeff m := by
  have h : (series a b t c n).eval 1 < radixRow := by
    simp only [series,eval_mul,eval_pow,eval_add,eval_C,eval_X,mul_one]
    have g : (1+4)^t * ((1+2)^(c-t)*(a+b)^n) ≤ 5^28 * 4096^28 := by
      rw [←mul_assoc]
      refine Nat.mul_le_mul ?_ ((Nat.pow_le_pow_left hab _).trans
        (Nat.pow_le_pow_right (by decide) hn))
      refine le_trans (b:=5^t * 5^(c-t)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)) ?_
      rw [←pow_add,Nat.add_sub_of_le ht]
      exact Nat.pow_le_pow_right (by decide) hc
    exact g.trans_lt (by unfold radixRow;decide +kernel)
  have z := polynomial_limb _ _ h m
  simpa only [coeff,packed,series,eval_mul,eval_pow,eval_add,eval_C,eval_X] using z

def old (a b t c n : ℕ) (F : ℕ → ℚ) :=
  (∑ m ∈ range (c+n+1),(coeff a b t c n m:ℚ)*F m) / (a:ℚ)^n

theorem oldEq (a b t c n : ℕ) (ha : 0<a) (hab : a+b ≤ 4096)
    (ht : t ≤ c) (hc : c ≤ 28) (hn : n ≤ 28) (F : ℕ → ℚ) :
    old a b t c n F =
      dualScan c t (fun j _ => scan n (Cohorts.unit n ((b:ℚ)/a)) fun l => F (j+l)) := by
  let P : ℕ[X] := (C a+C b*Polynomial.X)^n
  have p : ∀ j, dot P n F j = (a:ℚ)^n * lift n ((b:ℚ)/a) F j := by
    intro j
    have z := prepend a b ha n 0 1 (by simp) F j
    simpa [P, dot] using z
  have w := prepend 1 2 (by decide) (c-t) n P (deg ..) F
  have v := prepend 1 4 (by decide) t (c-t+n)
    ((C 1+C 2*Polynomial.X)^(c-t)*P) (natDegree_mul_le_of_le (deg ..) (deg ..)) F 0
  have e : t+(c-t+n)=c+n := by omega
  rw [e] at v
  simp only [w,p,Nat.cast_one,Nat.cast_ofNat,one_pow,one_mul,div_one] at v
  have first : old a b t c n F = dot (series a b t c n) (c+n) F 0 / (a:ℚ)^n := by
    simp only [old,dot,zero_add,coeffEq _ _ _ _ _ _ hab ht hc hn]
  rw [first,div_eq_iff (by positivity)]
  unfold series
  rw [v]
  simp only [lift,dualScan,scan,zero_add,Finset.sum_mul,mul_assoc]
  apply sum_congr rfl
  intro i _
  congr 1
  apply sum_congr rfl
  intro y _
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

#print axioms oldEq

def denom (u : ℕ) (w : Fin 11) := Reentry.den u w.val / 4096
def numer (u : ℕ) (w : Fin 11) := max (denom u w) (Reentry.num u w.val)

theorem measured {u : ℕ} (hu : Width u) :
    ∀ w, 0 < denom u w ∧ denom u w + numer u w ≤ 4096 ∧
      (numer u w : ℚ) / (denom u w : ℚ) = current u w := by
  rcases hu with rfl|rfl|rfl <;> decide +kernel

def arrivalWord (u k q p : ℕ) (s : Marked) (g : Key → ℚ) :=
  dualScan s.base.two s.two fun i h =>
    old (denom u (index p)) (numer u (index p)) s.three s.base.three (q-s.base.size)
      (fun m => if i+m<k then g (compress s (i+m) i h) else 0)

theorem arrivalWordEq {u q : ℕ} (hu : Width u) (hq : q≤28) (k p : ℕ) {s : Marked}
    (hs : Sound s q) (g : Key → ℚ) :
    arrivalWord u k q p s g =
      planned s (q-s.base.size) (current u (index p))
        (fun n t h => if n<k then g (compress s n t h) else 0) := by
  obtain ⟨pos,limited,eq⟩ := measured hu (index p)
  simp only [Sound,Counts.size] at hs
  simp only [arrivalWord,oldEq _ _ _ _ _ pos limited (by omega : s.three ≤ s.base.three)
    (by omega) (by omega : q-s.base.size ≤ 28),eq,planned,Nat.add_assoc]

#print axioms arrivalWordEq

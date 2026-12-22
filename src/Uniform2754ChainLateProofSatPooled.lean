import Uniform2754ChainLateProofSatRec
import Uniform2754ChainFootprintBlend

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Sparse
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

theorem sumRow (f : ℕ → ℕ) (m : ℕ) : Blend.rowSum f m = ∑ e ∈ range m, f e := by
  induction m with
  | zero => simp [Blend.rowSum]
  | succ m ih => rw [Blend.rowSum,ih,sum_range_succ]

def pooledDot (A : Deck) (k d : ℕ) (i : Bool) (Q : Page) :=
  ∑ s ∈ range (k+d+1), ∑ o : Bool, Blend.combine A 28 k d i o s * Q.pool o s

theorem pooledDotEq (A : Deck) (k d : ℕ) (i : Bool) (Q : Page) :
    (∑ e ∈ range (d+1), d.choose e *
      applyPacked A 0 28 k d i (fun o _ s => Q.pool o s) e) = pooledDot A k d i Q := by
  have eq (e : ℕ) (he : e < d+1) :
      applyPacked A 0 28 k d i (fun o _ s => Q.pool o s) e =
        ∑ s ∈ range (k+d+1), ∑ o : Bool,
          Blend.three (atCell A 28 k e (d-e) i) o s * Q.pool o s := by
    rw [applyPacked,_root_.Alias29.PairLite.dotEq _ _ _ _ _ _ he,
        _root_.Alias29.PairLite.flatten]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    simp [Fin.sum_univ_succ,Blend.three,add_mul,add_assoc]
  rw [pooledDot]
  simp only [Blend.combine,sumRow,sum_mul]
  conv_rhs =>
    arg 2
    ext s
    rw [sum_comm]
  rw [sum_comm (s := range (k+d+1))]
  refine sum_congr rfl fun e he => ?_
  rw [eq e (mem_range.mp he)]
  simp only [mul_sum,mul_assoc]

theorem poolRowsSum (u b n : ℕ) (A : Deck) (Q : Page) (i : Bool) (k cut : ℕ)
    (coef : ∀ d e, d ≤ n → e ≤ d →
      let L := Packed.pool u b n k (n-k)
      (Packed.packed L n / Packed.base L ^ slot n d e) % Packed.base L =
        Blend.coeff L d * d.choose e) :
    Larger.poolRows u b n 0 28 A k (n-k) i (fun o s _ => Q.pool o s) cut =
      ∑ d ∈ range (min (n+1) cut),
        Blend.weight u b n k (Packed.pool u b n k (n-k)) d * pooledDot A k d i Q := by
  rw [Larger.poolRows, compact]
  refine sum_congr rfl fun d hd => ?_
  have lim : d ≤ n := by have := mem_range.mp hd; omega
  rw [batchRow,Blend.weight,← pooledDotEq,mul_sum,mul_sum]
  refine sum_congr rfl fun e he => ?_
  have h : e ≤ d := Nat.le_of_lt_succ (mem_range.mp he)
  have c := coef d e lim h
  dsimp only at c
  rw [unpackAt,c,Packed.bump, Nat.add_sub_of_le h, Nat.add_assoc k e, Nat.add_sub_of_le h]
  ac_rfl

theorem suffixBound (T : ℕ → ℕ) (n start stop unit : ℕ)
    (w : ℕ → ℕ)
    (tail : ∀ d ≤ n, stop < d → T d = 0)
    (test : ∀ d ≤ stop, start ≤ d → T d ≤ w d * unit) :
    (∑ d ∈ range (n+1), T d) - (∑ d ∈ range (min (n+1) start), T d) ≤
      (∑ d ∈ range (stop+1), if start ≤ d then w d else 0) * unit := by
  have eq : range (min (n+1) start) = (range (n+1)).filter (fun d => d < start) := by
    ext d
    simp
  rw [eq,←sum_filter_add_sum_filter_not (range (n+1)) (fun d => d < start) T,
    Nat.add_sub_cancel_left, sum_mul]
  rw [←sum_filter_add_sum_filter_not ((range (n+1)).filter (fun d => ¬ d < start))
    (fun d => d ≤ stop) T]
  have zero : ∑ d ∈ ((range (n+1)).filter (fun d => ¬ d < start)).filter
      (fun d => ¬ d ≤ stop), T d = 0 := by
    apply sum_eq_zero
    intro d hd
    simp only [mem_filter,mem_range] at hd
    exact tail d (by omega) (by omega)
  rw [zero,add_zero]
  refine le_trans (sum_le_sum (g := fun d => (if start ≤ d then w d else 0)*unit)
    (fun d hd => ?_)) (sum_le_sum_of_subset (fun d hd => ?_))
  · simp only [mem_filter,mem_range] at hd
    rw [if_pos (by omega : start ≤ d)]
    exact test d (by omega) (by omega)
  simp only [mem_filter,mem_range] at hd ⊢
  omega

theorem highLE (u b n : ℕ) (A : Deck) (Q : Page) (i : Bool) (k c : ℕ) (hk : k ≤ n)
    (v : ℕ → ℕ)
    (test : ∀ d ≤ n-k, c ≤ d → pooledDot A k d i Q ≤ v d * unitSize n) :
    high u b n A Q i k c ≤
      (∑ d ∈ range (n-k+1), if c ≤ d then
        Blend.weight u b n k (Packed.pool u b n k (n-k)) d * v d else 0) * unitSize n := by
  obtain ⟨len,sym⟩ := Blend.pool_shape u b n k (n-k) (by omega)
  have size : (Packed.pool u b n k (n-k)).length ≤ n := by rw [len]; omega
  obtain ⟨coef,zero⟩ := Blend.coeff_spec n _ size sym
  rw [len] at zero
  simp only [high, poolRowsSum u b n A Q i k _ coef, min_self]
  apply suffixBound
  · intro d hd h
    simp only [Blend.weight,zero d hd h,zero_mul]
  · intro d hd h
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (test d hd h)

theorem pooledDotLE (A : Deck) (k d : ℕ) (i : Bool) (Q : Page)
    (unit : ℕ) (v R : Bool → ℕ → ℕ)
    (rates : ∀ o s, s ≤ k+d → Blend.combine A 28 k d i o s = R o s)
    (cover : ∀ o s, s ≤ k+d → R o s ≠ 0 → Q.pool o s ≤ v o s * unit) :
    pooledDot A k d i Q ≤
      (∑ s ∈ range (k+d+1), ∑ o : Bool, R o s * v o s) * unit := by
  rw [pooledDot, sum_mul]
  refine sum_le_sum fun s hs => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hs)
  rw [sum_mul]
  refine sum_le_sum fun o _ => ?_
  rw [rates o s le, Nat.mul_assoc]
  by_cases h : R o s = 0
  · simp [h]
  exact Nat.mul_le_mul_left _ (cover o s le h)

#print axioms highLE
#print axioms pooledDotLE
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

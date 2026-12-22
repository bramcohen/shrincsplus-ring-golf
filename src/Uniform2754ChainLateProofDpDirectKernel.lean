import Alias29Radix

/-! Matrix products for the grouped direct recurrence. One outer digit holds
all early/late splits of a degree. Multiplication by the reversed columns
places every requested dot product in the same outer digit. -/
namespace Uniform2754.DirectKernel
open Finset Alias29.Radix

def slice (bits pos x : ℕ) := (x >>> (bits * pos)) &&& (2^bits - 1)

theorem slice_eq (bits pos x : ℕ) : slice bits pos x = unpack (2^bits) x pos := by
  rw [slice, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
  induction pos generalizing x with
  | zero => simp [unpack]
  | succ pos ih =>
    rw [unpack, ← ih, Nat.div_div_eq_div_mul, pow_succ']

theorem encode_lt {B m : ℕ} {f : ℕ → ℕ} (h : ∀ e < m, f e < B) :
    encode B m f < B^m := by
  induction m with
  | zero => simp [encode]
  | succ m ih =>
    have a := ih (fun e he => h e (by omega))
    have b : (f m + 1) * B^m ≤ B * B^m := Nat.mul_le_mul_right _ (h m (by omega))
    rw [add_mul, one_mul] at b
    unfold encode at *
    rw [sum_range_succ, pow_succ']
    omega

variable {L : ℕ}

def vector (R : ℕ) (v : Fin L → ℕ) := ∑ i, v i * R^i.val

def columns (R : ℕ) (a : Fin L → ℕ) := ∑ j, a j * R^(L-1-j.val)

theorem middle {R : ℕ} (v a : Fin L → ℕ) (hl : 0 < L)
    (small : (∑ i, ∑ j, v i * a j) < R) :
    unpack R (vector R v * columns R a) (L-1) = ∑ i, v i * a i := by
  let w := fun p : Fin L × Fin L => v p.1 * a p.2
  let d := fun p : Fin L × Fin L => p.1.val + (L-1-p.2.val)
  have eq : vector R v * columns R a = pack R w d := by
    unfold vector columns pack
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by simp only [w,d,pow_add]; ring
  rw [eq, recover R w d (2*L) (fun p => by unfold d; omega)
    (by rw [Fintype.sum_prod_type]; exact small) (L-1) (by omega)]
  unfold atDegree
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have key (j : Fin L) : d (i,j) = L-1 ↔ j = i := by
    simp only [d, Fin.ext_iff]
    omega
  simp only [key, w, sum_ite_eq', mem_univ, if_true]

/-- The outer digit is itself the encoding of the vector of dot products.
The cross-term bound also rules out carries from lower outer digits. -/
theorem matrix (bits m : ℕ) (v : Fin L → ℕ) (a : Fin L → ℕ → ℕ)
    (hl : 0 < L) (small : ∀ e < m, (∑ i, ∑ j, v i * a j e) < 2^bits) :
    slice (bits*m) (L-1)
      (vector (2^(bits*m)) v * columns (2^(bits*m)) (fun j => encode (2^bits) m (a j))) =
    encode (2^bits) m (fun e => ∑ i, v i * a i e) := by
  have expand (i j : Fin L) : v i * encode (2^bits) m (a j) =
      ∑ e ∈ range m, v i * a j e * (2^bits)^e := by
    simp only [encode, mul_sum, mul_assoc]
  rw [slice_eq, middle _ _ hl]
  · simp only [expand]
    simp only [encode, sum_mul]
    rw [sum_comm]
  · simp only [expand]
    simp_rw [show ∀ i, (∑ j, ∑ e ∈ range m, v i * a j e * (2^bits)^e) =
      ∑ e ∈ range m, ∑ j, v i * a j e * (2^bits)^e from fun _ => sum_comm]
    rw [sum_comm, pow_mul]
    simp only [← sum_mul]
    exact encode_lt small

/-- Four outputs per follower count, at most 29 follower counts.
Both the rates and continuations are rounded upward before packing. -/
theorem bounded_matrix (m : ℕ) (v : Fin L → ℕ) (a : Fin L → ℕ → ℕ)
    (hl : 0 < L) (limit : L ≤ 116)
    (hv : ∀ i, v i ≤ 2^112) (ha : ∀ j e, e < m → a j e ≤ 2^112) :
    slice (240*m) (L-1)
      (vector (2^(240*m)) v * columns (2^(240*m)) (fun j => encode (2^240) m (a j))) =
    encode (2^240) m (fun e => ∑ i, v i * a i e) := by
  apply matrix _ _ _ _ hl
  intro e he
  calc
    _ ≤ ∑ _i : Fin L, ∑ _j : Fin L, (2^112 : ℕ) * 2^112 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => Nat.mul_le_mul (hv i) (ha j e he)
    _ = L * (L * (2^112 * 2^112)) := by simp
    _ ≤ 116 * (116 * (2^112 * 2^112)) :=
      Nat.mul_le_mul limit (Nat.mul_le_mul_right _ limit)
    _ < 2^240 := by decide +kernel

#print axioms matrix
#print axioms bounded_matrix
end Uniform2754.DirectKernel

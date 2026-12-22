import Uniform2754LateProductFastRaw
import Uniform2754ChainLateProofDpDirectBundleDigits

/-! Carry bounds and indexing for the packed rate products. -/
namespace Uniform2754.LateProduct.Fast
open Alias29.Radix Finset Uniform2754.DirectKernel
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096

theorem sum_digits (f : ℕ → ℕ) (n : ℕ) :
    Raw.digits f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [Raw.digits]
  | succ n ih => rw [Raw.digits, ih, sum_range_succ]

theorem chunks {M : Type} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    (∑ j ∈ range (a*b), f j) = ∑ i ∈ range a, ∑ j ∈ range b, f (i*b+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem restore (B n x : ℕ) :
    encode B n (unpack B x) + x/B^n * B^n = x := by
  induction n generalizing x with
  | zero => simp [encode]
  | succ n ih =>
    have eq : encode B (n+1) (unpack B x) =
        encode B n (unpack B (x/B)) * B + x % B := by
      simp only [encode, sum_range_succ', unpack, pow_zero, mul_one, pow_succ, sum_mul, mul_assoc]
    rw [eq, pow_succ', ← Nat.div_div_eq_div_mul, mul_comm B (B^n), ← mul_assoc,
      add_comm _ (x%B), add_assoc, ← add_mul, ih, mul_comm (x/B), Nat.mod_add_div]

theorem read_eq (x s : ℕ) : read x s = unpack (2^768) x s := slice_eq 768 s x

private theorem as_bundle (A m L : ℕ) (ha : A < 2^(768*(m*L))) :
    A = bundle (2^768) (fun e : Fin m => fun i : Fin L => read A (e.val*L+i.val)) := by
  have h := restore (2^768) (m*L) A
  rw [pow_mul] at ha
  rw [Nat.div_eq_of_lt ha, zero_mul, add_zero, encode, chunks _ m L] at h
  simp only [bundle, read_eq, ← Fin.sum_univ_eq_sum_range] at *
  exact h.symm

private theorem prices_eq (X P : ℕ) (C : Bool → ℕ) (j s : ℕ) :
    prices X P C j s <<< (3072*s) =
      ∑ t ∈ range 4, lane X P C j (s*4+t) * (2^768)^(s*4+t) := by
    have div (t : ℕ) (ht : t < 4) : (s*4+t)/4 = s := by omega
    have rem (t : ℕ) (ht : t < 4) : (s*4+t)%4 = t := by omega
    have low (t : ℕ) : (s*4+t)%2 = t%2 := by omega
    have sh (t : ℕ) : (2^768:ℕ)^(s*4+t) = 2^(768*t) * 2^(3072*s) := by
      rw [← pow_mul, ← pow_add, show 768*(s*4+t) = 768*t+3072*s by omega]
    have idx (t : ℕ) (h : t < 4) : lane X P C j (s*4+t) =
        let v := read (C (decide (t ≥ 2))) s * (X^(j-s) <<< 64)
        if t%2 = 0 then up v (22*(j-s)) else up (v*P) (22*(j-s+1)) := by
      unfold lane
      rw [div t h, rem t h, low]
      simp only [Nat.shiftLeft_eq, mul_assoc]
    simp only [sum_range_succ, sum_range_zero, zero_add, sh]
    rw [idx 0 (by decide), idx 1 (by decide), idx 2 (by decide), idx 3 (by decide)]
    unfold prices
    simp only [Nat.shiftLeft_eq, add_mul, mul_assoc, mul_zero, pow_zero, one_mul]
    rfl

private theorem as_vector (X P : ℕ) (C : Bool → ℕ) (j : ℕ) :
    vector X P C j =
      DirectKernel.columns (2^768)
        (fun r : Fin (4*(j+1)) => lane X P C j (4*(j+1)-1-r.val)) := by
  let L := 4*(j+1)
  let f := fun r => lane X P C j r * (2^768)^r
  have eq : vector X P C j = ∑ r ∈ range L, f r := by
    rw [vector, sum_digits, show L = (j+1)*4 by unfold L; omega, chunks f (j+1) 4]
    apply sum_congr rfl
    intro s _
    exact prices_eq X P C j s
  rw [eq, ← sum_range_reflect f L, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem entry_eq {u b k d A X P : ℕ} {i : Bool} {C : Bool → ℕ}
    (ha : RateOK u b k d i A) (h : k+d ≤ 28) (fit : fits X P C (k+d) = true)
    {e : ℕ} (he : e < d+1) :
    entry A X P C (k+d) e = up
      (∑ r ∈ range (4*(k+d+1)),
        read A (e*(4*(k+d+1))+(4*(k+d+1)-1-r)) * lane X P C (k+d) r) 368 := by
  let L := 4*(k+d+1)
  let v := fun g : Fin (d+1) => fun r : Fin L => read A (g.val*L+r.val)
  let a := fun r : Fin L => fun _ : ℕ => lane X P C (k+d) (L-1-r.val)
  have hr (r : Fin L) : L-1-r.val < L := by omega
  have hv (g : Fin (d+1)) (r : Fin L) : v g r ≤ 2^408 := by
    have z := (ha.2 g.val g.isLt _ (hr r)).1
    dsimp only [v, L] at *
    rwa [show 4*(k+d+1)-1-(4*(k+d+1)-1-r.val) = r.val by omega] at z
  have hw (r : Fin L) (l : ℕ) (_ : l < 1) : a r l ≤ 2^336 := by
    simp only [fits, List.all_eq_true, List.mem_range, decide_eq_true_eq] at fit
    exact fit _ (hr r)
  have lim := bundleRoom (m := 1) (bits := 768) (v := v) (a := a)
    (by omega) (by unfold L; omega) (by decide : 408+336+24 ≤ 768) hv hw
  have eq := bundleMatrix 768 1 v a (by unfold L; omega) lim ⟨e,he⟩
  simp only [encode, sum_range_one, pow_zero, mul_one] at eq
  let f := fun r => read A (e*L+(L-1-r)) * lane X P C (k+d) r
  change up (read (A * vector X P C (k+d)) (e*L+(L-1))) 368 =
    up (∑ r ∈ range L, f r) 368
  apply congrArg (fun z => up z 368)
  rw [← sum_range_reflect f L, ← Fin.sum_univ_eq_sum_range]
  have first : A = bundle (2^768) v := as_bundle _ _ _ ha.1
  have second : vector X P C (k+d) = DirectKernel.columns (2^768) (fun r => a r 0) :=
    as_vector X P C (k+d)
  conv_lhs => rw [first, second]
  refine eq.trans (sum_congr rfl fun r _ => ?_)
  simp only [v, a, f, show L-1-(L-1-r.val) = r.val by omega]

end Uniform2754.LateProduct.Fast

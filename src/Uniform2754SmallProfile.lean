import Uniform2754SmallBase
namespace Uniform2754.Small.Packed.Profile
open Finset Alias29.Radix
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 60000
abbrev R : ℕ := 2^256
def lift (f : ℕ → ℕ) (n : ℕ) := totalN (fun i => f i * R^i) (n+1)
def bounded (f : ℕ → ℕ) (n : ℕ) := (List.range (n+1)).all (fun i => decide (f i < R))
theorem unique {f g : ℕ → ℕ} {n : ℕ} (hf : ∀ i ≤ n, f i < R)
  (hg : bounded g n = true) (eq : (∑ i ∈ range (n+1), (f i:ℤ)*(R:ℤ)^i) = (lift g n:ℤ))
  (i : ℕ) (hi : i ≤ n) : f i = g i := by
 simp only [bounded,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq] at hg
 have same : encode R (n+1) f = encode R (n+1) g := by
  apply (Nat.cast_injective (R:=ℤ))
  simpa only [lift,totalNeq,encode,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using eq
 have h := congrArg (fun z => unpack R z i) same
 exact (extract R (by decide) _ _ (fun j hj => hf j (by omega)) _ (by omega : i < n+1)).symm.trans
  (h.trans (extract R (by decide) _ _ (fun j hj => hg j (by omega)) _ (by omega)))
def part (x j : ℕ) := (x >>> (18*j)) % 2^18
def term (k m x : ℕ) : ℤ :=
 let w := (x >>> 73)
 let a := part x 0 + R * part x 1
 let b := part x 2 + R * part x 3
 let z : ℤ := ↑(w * a^k * b^m)
 if (x >>> 72) % 2 = 0 then z else -z
end Uniform2754.Small.Packed.Profile

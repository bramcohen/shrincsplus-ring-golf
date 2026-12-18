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

def chunk (k m x : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => term k m ((x >>> (96*n)) % 2^96) + chunk k m x n

def evaluate (pack : List ℕ) (k m : ℕ) := (pack.map (fun x => chunk k m x 32)).sum

def cell (s k m : ℕ) (pack : List ℕ) : Bool :=
  bounded (Series.low s k m) (k+m) &&
  decide (evaluate pack k m = (lift (Series.low s k m) (k+m):ℤ))

def test (s : ℕ) (pack : List ℕ) :=
  (List.range 9).all fun k => (List.range (9-k)).all fun m => cell s k m pack

theorem verified {s k m : ℕ} {pack : List ℕ} {f : ℕ → ℕ}
    (check : test s pack = true) (hk : k+m ≤ 8)
    (hf : ∀ i ≤ k+m, f i < R)
    (eq : (∑ i ∈ range (k+m+1), (f i:ℤ)*(R:ℤ)^i) = evaluate pack k m)
    (i : ℕ) (hi : i ≤ k+m) : f i = Series.low s k m i := by
  simp only [test,List.all_eq_true,List.mem_range,cell,Bool.and_eq_true,decide_eq_true_eq] at check
  have h := check k (by omega) m (by omega)
  exact unique hf h.1 (eq.trans h.2) i hi

#print axioms verified
end Uniform2754.Small.Packed.Profile

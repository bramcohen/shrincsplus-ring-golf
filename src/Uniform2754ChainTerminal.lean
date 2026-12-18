import Uniform2754ChainCompactFullBatch
import Uniform2754ChainDetailedCap

/-! The terminal contraction packs dyadic prices directly at the stride
used by the endpoint checks. Each edge gives a whole 66-lane word. Only
the convolution needs a no-carry estimate, since the final sum of words
is an equality of encodings, without extracting fields of that sum. -/
namespace Uniform2754.ChainCompact.Full.Batch
open Finset _root_.Alias29.Radix _root_.Alias29.Convolve
open Short2755.Primary.RootGame.Alias29.Lanes
open Uniform2754.Small
set_option maxHeartbeats 650000
set_option maxRecDepth 26000
set_option exponentiation.threshold 200000

namespace Terminal

def base : ℕ := 2^1536

def spreadAt (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => spreadAt f n + (f n <<< (1536*n))

theorem spreadAt_eq (f : ℕ → ℕ) (n : ℕ) :
    spreadAt f n = encode base n f := by
  induction n with
  | zero => simp [spreadAt,encode]
  | succ n ih =>
    rw [spreadAt,ih,Nat.shiftLeft_eq,pow_mul]
    unfold encode
    rw [sum_range_succ]
    rfl

theorem reversed_eq (a : ℕ → ℕ) :
    spreadAt (fun j => a (11-j)) 12 = reversed base (fun j => a j.val) := by
  rw [spreadAt_eq,encode,reversed,pack]
  simp only [flipAt]
  trans ∑ j ∈ range 12, a j * base^(11-j)
  · rw [← sum_range_reflect (fun j => a j * base^(11-j)) 12]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show 11-(12-1-i)=i by omega]
  exact (Fin.sum_univ_eq_sum_range (fun j => a j * base^(11-j)) 12).symm

theorem padded_eq (v : ℕ → ℕ) :
    spreadAt (fun j => v (min 65 (j-6))) 83 = padded base v := by
  rw [spreadAt_eq]
  exact (Fin.sum_univ_eq_sum_range (fun j => v (min 65 (j-6)) * base^j) 83).symm

theorem low (x n : ℕ) : x % base^n = encode base n (unpack base x) := by
  induction n with
  | zero => simp [encode,Nat.mod_one]
  | succ n ih =>
    rw [pow_succ,Nat.mod_mul,ih]
    simp only [encode,sum_range_succ]
    rw [field base x n,Nat.mul_comm (base^n)]

/-- A zero kernel occurs for a purely flat row. Skip its 83 price reads. -/
def windowAt (m x : ℕ) (v : ℕ → ℕ) :=
  if x = 0 then 0 else
    let prices := spreadAt (fun j => v (min 65 (j-6))) 83
    ((x * prices) >>> (1536*(18-m))) % base^65

theorem windowAt_eq (m x : ℕ) (v : ℕ → ℕ) :
    windowAt m x v = ((x * padded base v) >>> (1536*(18-m))) % base^65 := by
  unfold windowAt
  split
  · rename_i h
    rw [h,zero_mul,Nat.zero_shiftRight,Nat.zero_mod]
  · simp only [padded_eq]

def productLanes (m : ℕ) (a v : ℕ → ℕ) :=
  windowAt m (spreadAt (fun j => a (11-j)) 12) v

theorem productLanes_eq (m : ℕ) (a v : ℕ → ℕ) (hm : m ≤ 6)
    (ha : ∀ j, a j < 2^160) (hv : ∀ j, v j ≤ 2^244) :
    productLanes m a v =
      encode base 65 (fun i => ∑ j : Fin 12, a j * v (nextLane (i+1) j m)) := by
  let kernel : Kernel := fun j => a j
  have hk : ∑ j, kernel j ≤ 12 * 2^160 := by
    simpa [kernel] using (sum_le_sum (s:=univ) fun j : Fin 12 => fun _ => (ha j).le)
  have hp : ∑ i : Fin 83, v (knots i) ≤ 83 * 2^244 := by
    simpa using (sum_le_sum (s:=univ) fun i : Fin 83 => fun _ => hv (knots i))
  have hs : (∑ j, kernel j) * (∑ i : Fin 83, v (knots i)) < base :=
    (Nat.mul_le_mul hk hp).trans_lt (by decide)
  rw [productLanes,windowAt_eq,reversed_eq,low]
  unfold encode
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have shift := shiftEntry 1536 (reversed base kernel * padded base v) i (18-m)
  rw [show 18-m+i = 17+(i+1)-m by omega] at shift
  exact congrArg (· * base^i) (shift.trans
    (_root_.Alias29.Convolve.read base kernel v hs m (i+1) hm (by omega)))

def ones := spreadAt (fun _ => 1) 65

def word (o : Mix.Outcome) (m : ℕ) (v : ℕ → ℕ) :=
  let e : Cell.Entry := ⟨m,1,o.raw,0,0⟩
  let mean := v 0
  Cell.mass e * mean +
    ((Cell.fixed e * mean * ones + productLanes m (Cell.coeff e) v) <<< 1536)

theorem split66 (f : ℕ → ℕ) :
    encode base 66 f = f 0 + (encode base 65 (fun i => f (i+1)) <<< 1536) := by
  rw [encode,sum_range_succ' (n:=65),add_comm,Nat.shiftLeft_eq,encode,sum_mul]
  rw [pow_zero,mul_one]
  apply congrArg (f 0 + ·)
  apply sum_congr rfl
  intro j _
  rw [pow_succ,mul_assoc]
  rfl

theorem constant_add (x : ℕ) (g : ℕ → ℕ) :
    x * ones + encode base 65 g = encode base 65 (fun i => x + g i) := by
  simp only [ones,spreadAt_eq,encode,mul_sum,add_mul,one_mul,sum_add_distrib]

theorem tailPay (o : Mix.Outcome) (m : ℕ) (v : ℕ → ℕ) (i : ℕ) :
    pay o m (i+1) v = Cell.fixed ⟨m,1,o.raw,0,0⟩ * v 0 +
      ∑ j : Fin 12, Cell.coeff ⟨m,1,o.raw,0,0⟩ j * v (nextLane (i+1) j m) := by
  simp only [pay,Nat.succ_ne_zero,if_false,End.sumN,End.maprange]
  rw [← Fin.sum_univ_eq_sum_range]

theorem word_eq (o : Mix.Outcome) (m : ℕ) (v : ℕ → ℕ)
    (hm : m ≤ 6) (hv : ∀ j, v j ≤ 2^244) :
    word o m v = encode base 66 (fun i => pay o m i v) := by
  let e : Cell.Entry := ⟨m,1,o.raw,0,0⟩
  have ha (j : ℕ) : Cell.coeff e j < 2^160 := by
    simp only [e,Cell.coeff,one_mul,fieldAt]
    exact Nat.mod_lt _ (by decide)
  refine Eq.trans ?_ (split66 (fun i => pay o m i v)).symm
  refine congrArg (fun x : ℕ => Cell.mass e * v 0 + (x <<< 1536)) ?_
  refine Eq.trans (congrArg (Cell.fixed e * v 0 * ones + ·)
    (productLanes_eq m (Cell.coeff e) v hm ha hv)) ?_
  refine Eq.trans (constant_add _ _) ?_
  exact congrArg (encode base 65) (funext (fun i => (tailPay o m v i).symm))

theorem many (os : List Mix.Outcome) (m : ℕ) (v : Mix.Outcome → ℕ → ℕ)
    (hm : m ≤ 6) (hv : ∀ o j, v o j ≤ 2^244) :
    (os.map fun o => word o m (v o)).sum =
      encode base 66 (fun i => (os.map fun o => pay o m i (v o)).sum) := by
  induction os with
  | nil => simp [encode]
  | cons o os ih =>
    simp only [List.map_cons,List.sum_cons]
    refine Eq.trans (congrArg₂ (· + ·) (word_eq o m (v o) hm (hv o)) ih) ?_
    simp only [encode,add_mul,sum_add_distrib]

end Terminal

def termRole (blob : Full.Blob) (p : Page.Store) (q u : ℕ) (s : Mix.State)
    (t l r : ℕ) (high : Bool) : ℕ :=
  let m := t+l
  let os := End.cells (s.k+m) (blob (Packed.shape u 10) s.k r m)
  (os.map fun o => Terminal.word o m (destination p q 10 (Mix.next s t l o) high)).sum

theorem termRole_eq (blob : Full.Blob) (p : Page.Store) (q u : ℕ) (s : Mix.State)
    (t l r : ℕ) (high : Bool) (hk : s.k+t+l ≤ 8) (hm : t+l ≤ 4) :
    termRole blob p q u s t l r high =
      encode (2^1536) 66 (fun i => Full.role blob p q u 10 s i t l r high) := by
  simp only [termRole,Full.role,destination,if_true]
  exact Terminal.many (End.cells (s.k+(t+l)) (blob (Packed.shape u 10) s.k r (t+l))) (t+l)
    (fun o => Page.terminal q (Mix.next s t l o)) (by omega)
    (fun _ _ => ChainDetailed.dyadicCap ..)

#print axioms termRole_eq
end Uniform2754.ChainCompact.Full.Batch

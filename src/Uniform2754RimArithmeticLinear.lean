import Uniform2754RimArithmeticGroup
import Uniform2754RimArithmeticCenterProof

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
namespace Linear
set_option maxHeartbeats 1200000
open Pool

abbrev Curve := ℕ → ℤ
abbrev Matrix := ℕ → ℕ → ℤ

def dot (n : ℕ) (k t : Curve) : ℤ :=
  ((List.range (n+1)).map fun i => k i * t i).sum

def row (p : Pattern) (c f : ℕ) : Curve := fun i => (kernel p c f i : ℤ)

def base (A : ℕ) (U : Curve) (T : Moments) (c : ℕ) (p : Pattern) (v : Cut) : ℤ :=
  dot c (row p c 0) (fun i => A * U i + T v i 1) +
  dot (c+1) (row p c 1) U

def slope (U : Curve) (c : ℕ) (p : Pattern) : ℤ :=
  dot c (row p c 0) (fun i => -U i)

private theorem distribute (L : List ℕ) (k t u : Curve) (d : ℤ) :
    (L.map fun i => k i * (t i + d * u i)).sum =
      (L.map fun i => k i * t i).sum + d * (L.map fun i => k i * u i).sum := by
  induction L with
  | nil => simp
  | cons z L ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem contract_one (A : ℕ) (U : Curve) (T : Moments) (hu : ∀ v i, T v i 0 = U i)
    (c : ℕ) (p : Pattern) (v : Cut) (d : ℕ) :
    contract A T p v d c 1 = base A U T c p v + (d:ℤ) * slope U c p := by
  have h (i : ℕ) : ((A:ℤ) - d) * U i + T v i 1 =
      (A * U i + T v i 1) + (d:ℤ) * (-U i) := by ring
  simp [contract,show List.range 2 = [0,1] from rfl,hu,base,slope,dot,row,h,-mul_neg]
  rw [distribute _ (fun i => (kernel p c 0 i : ℤ)) (fun i => A * U i + T v i 1) (fun i => -U i) d]
  ring

def aggregate (L : Hist Pattern) (f : ℕ) : Matrix := fun c i =>
  eval L (fun p => row p c f i)

theorem eval_dot (L : Hist Pattern) (f c n : ℕ) (t : Curve) :
    eval L (fun p => dot n (row p c f) t) = dot n (aggregate L f c) t := by
  simp only [dot,eval_map_sum,eval_right,aggregate]

def step (K D F : Matrix) (A : ℕ) (U V : Curve) (c : ℕ) : ℤ :=
  dot c (K c) (fun i => A * U i + V i) + dot (c+1) (F c) U +
  dot c (D c) (fun i => -U i)

theorem dot_congr (n : ℕ) (k l t u : Curve)
    (hk : ∀ i, k i = l i) (ht : ∀ i ≤ n, t i = u i) :
    dot n k t = dot n l u := by
  unfold dot
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [hk i,ht i (Nat.le_of_lt_succ (List.mem_range.mp hi))]

theorem step_congr (K D F K' D' F' : Matrix) (A : ℕ) (U V U' V' : Curve)
    (c : ℕ) (hk : ∀ i, K c i = K' c i) (hd : ∀ i, D c i = D' c i)
    (hf : ∀ i, F c i = F' c i)
    (hu : ∀ i ≤ c+1, U i = U' i) (hv : ∀ i ≤ c, V i = V' i) :
    step K D F A U V c = step K' D' F' A U' V' c := by
  unfold step
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (dot_congr _ _ _ _ _ hk (by intro i hi; rw [hu i (by omega),hv i hi]))
    (dot_congr _ _ _ _ _ hf hu)) (dot_congr _ _ _ _ _ hd (by intro i hi; rw [hu i (by omega)]))

end Linear
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

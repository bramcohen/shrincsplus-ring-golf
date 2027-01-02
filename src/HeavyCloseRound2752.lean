import HeavyCloseLinear2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool

open LoadFamily

def pay (r : Row) (t : ℕ) (s : State) (p : Prices) (i : ℕ) (v : Move) :=
  emit (fun _ _ _ => p.get v.check) r t s {} (scaleMove (choose s.center i) v)

def emitCount (r : Row) (t : ℕ) (s : State) (p : Prices) (i : ℕ) :=
  if t == r.last && i != s.center then []
  else (uniformMoves r t s i).flatMap (pay r t s p i)

def output (r : Row) (t : ℕ) (s : State) (p : Prices) :=
  (List.range (s.center+1)).flatMap (emitCount r t s p)

theorem pay_bound {r : Row} {t : ℕ} (cl : closing r t = true)
    (s : State) (p : Prices) (i : ℕ) (v : Move) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) :
    (choose s.center i : ℚ) * perMove r t s p f v ≤ value f (pay r t s p i v) := by
  refine le_trans (le_of_eq ?_) (value_emit (fun _ _ _ => p.get v.check) r t s {}
    (scaleMove (choose s.center i) v) f nn)
  simp only [perMove,amount,multiplier,scaleMove,cl,if_true,Nat.cast_mul]
  change _ = _ * f (target r t s {} v)
  ring

theorem count_bound {r : Row} {t : ℕ} (cl : closing r t = true)
    (s : State) (p : Prices) (i : ℕ) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) :
    (choose s.center i : ℚ) * perCount r t s p f i ≤ value f (emitCount r t s p i) := by
  rw [perCount,emitCount]
  split
  · simp [value]
  rw [mul_list_sum,List.map_map,value,sum_bind]
  apply List.sum_le_sum
  intro v _
  exact pay_bound cl s p i v f nn

theorem output_bound {r : Row} {t : ℕ} (cl : closing r t = true)
    (s : State) (p : Prices) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) :
    linear r t s p f ≤ value f (output r t s p) := by
  rw [linear,← listBinomial,output,value,sum_bind]
  apply List.sum_le_sum
  intro i _
  exact count_bound cl s p i f nn

#print axioms pay_bound
#print axioms count_bound
#print axioms output_bound
end ClosePool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

import HeavyCloseFees2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool

open LoadFamily

def perMove (r : Row) (t : ℕ) (s : State) (p : Prices) (f : State → ℚ) (v : Move) :=
  (p.get v.check : ℚ) * ((v.weight : ℚ) / 2^v.shift / unit * f (target r t s {} v))

def perCount (r : Row) (t : ℕ) (s : State) (p : Prices) (f : State → ℚ) (i : ℕ) :=
  if t == r.last && i != s.center then 0
  else ((uniformMoves r t s i).map (perMove r t s p f)).sum

def linear (r : Row) (t : ℕ) (s : State) (p : Prices) (f : State → ℚ) :=
  binomial s.center (perCount r t s p f)

theorem linear_add (r : Row) (t : ℕ) (s : State) (p q : Prices) (f : State → ℚ) :
    linear r t s (p.add q) f = linear r t s p f + linear r t s q f := by
  rw [linear,linear,linear,← binomial_add]
  apply congrArg (binomial s.center)
  funext i
  unfold perCount
  split
  · simp
  generalize uniformMoves r t s i = vs
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    simp only [perMove,get_add,Nat.cast_add]
    ring

theorem source_eq {r : Row} {t : ℕ} (cl : closing r t = true)
    (x s : State) (m : Marks) (e : x.reset r t = masked s m)
    (h : m.active.length ≤ s.center) (w : ℕ) (f : State → ℚ) :
    (w:ℚ) * step rankPrice r t f x = linear r t s (fees r t s m w) f := by
  rw [closeStep cl f _ _ e h,linear,binomial,binomial,mul_sum]
  change ∑ i ∈ range (s.center+1), _ = _
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,closeUniform cl,perCount]
  apply congrArg ((s.center.choose i : ℚ) * ·)
  split
  · exact mul_zero _
  simp only [mul_list_sum,List.map_map,Function.comp_def,perMove,get_fees,Nat.cast_mul,mul_assoc]

#print axioms linear_add
#print axioms source_eq
end ClosePool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

import HeavyRankOracle2752
import Uniform2754IncompleteD1MaskClose

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace ClosePool

open LoadFamily

set_option maxHeartbeats 1300000

structure Prices where
  skip : ℕ
  old : ℕ
  extra : ℕ

def Prices.get (p : Prices) : Check → ℕ
  | .skip => p.skip
  | .old => p.old
  | .leave | .join => p.extra

def Prices.add (p q : Prices) : Prices :=
  ⟨p.skip+q.skip,p.old+q.old,p.extra+q.extra⟩

theorem get_add (p q : Prices) (c : Check) :
    (p.add q).get c = p.get c + q.get c := by
  cases c <;> rfl

def charge (r : Row) (t : ℕ) (s : State) (m : Marks) (c : Check) :=
  let x := m.update s.center (2^(t%4)) c
  LastRank.oracle t (t == r.last) (x.active ++ x.retired)

def fees (r : Row) (t : ℕ) (s : State) (m : Marks) (w : ℕ) : Prices :=
  ⟨w * charge r t s m .skip,w * charge r t s m .old,w * charge r t s m .join⟩

theorem get_fees (r : Row) (t : ℕ) (s : State) (m : Marks) (w : ℕ) (v : Move) :
    (fees r t s m w).get v.check = w * moveRate r t s v m := by
  rw [moveRateEq]
  simp only [fees,charge,LastRank.oracle_eq,updated,masked]
  cases v.check with
  | skip | old | join => rfl
  | leave =>
    apply congrArg (w * ·)
    exact markPricePerm List.perm_middle.symm _ _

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

end ClosePool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

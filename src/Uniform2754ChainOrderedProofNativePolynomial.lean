import Uniform2754ChainOrderedProofNativeInteger
import Alias29Radix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.Packed
open Finset Polynomial _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem aligned {x y p a b : ℕ} (eq : x+p*a = y+p*b) (hx : x<y+p) (hy : y<x+p) :
    x=y ∧ a=b := by
  rcases lt_trichotomy a b with h | h | h
  · have q := Nat.mul_le_mul_left p (show a+1≤b by omega)
    rw [Nat.mul_succ] at q
    omega
  · subst b;omega
  have q := Nat.mul_le_mul_left p (show b+1≤a by omega)
  rw [Nat.mul_succ] at q
  omega

def ix (n m j c r : ℕ) :=
  (n+m-j)+(n+1)*((n-r)+(n+1)*(n-c))

theorem isolate {n m j c r a b : ℕ} (hm : m≤n) (hj : j+c+r≤n) (hab : a+b≤n)
    (h : ix n m j c r = ix n 0 0 a b) : j=m ∧ a=c ∧ b=r := by
  unfold ix at h
  obtain ⟨q,z⟩ := aligned h (by omega) (by omega)
  obtain ⟨x,y⟩ := aligned z (by omega) (by omega)
  omega

def terminalPoly (n m : ℕ) (T : ℕ → ℕ → ℕ) : ℕ[X] :=
  ∑ a ∈ range (n-m+1), ∑ b ∈ range (n-m-a+1), Polynomial.C (T a b) * Polynomial.X^(ix n 0 0 a b)

theorem terminalAt {n m j c r : ℕ} (T : ℕ → ℕ → ℕ) (hm : m≤n) (hj : j+c+r≤n) :
    (terminalPoly n m T).coeff (ix n m j c r) = if j=m then T c r else 0 := by
  simp only [terminalPoly,finsetSum_coeff,coeff_C_mul_X_pow]
  split
  · rename_i h
    subst j
    rw [sum_eq_single_of_mem c (mem_range.mpr (by omega))]
    · rw [sum_eq_single_of_mem r (mem_range.mpr (by omega))]
      · rw [if_pos (by unfold ix;omega)]
      intro b hb ne
      rw [if_neg]
      intro eq
      exact ne (isolate hm hj (by simp at hb;omega) eq).2.2
    intro a ha ne
    refine sum_eq_zero fun b hb => if_neg ?_
    intro eq
    exact ne (isolate hm hj (by simp at ha hb;omega) eq).2.1
  rename_i ne
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => if_neg ?_
  intro eq
  exact ne (isolate hm hj (by simp at ha hb;omega) eq).1

def atom (n : ℕ) (t : Tick) : ℕ[X] :=
  Polynomial.C t.idle + Polynomial.C t.fresh * Polynomial.X^(n+1) + Polynomial.C t.joins * Polynomial.X^((n+1)*(n+1)) + Polynomial.C t.select * Polynomial.X^1

def series (n m : ℕ) (T : ℕ → ℕ → ℕ) : List Tick → ℕ[X]
  | [] => terminalPoly n m T
  | t::L => atom n t * series n m T L

theorem shiftFresh {n m j c r : ℕ} (h : r<n) :
    ix n m j c r = ix n m j c (r+1) + (n+1) := by
  unfold ix
  rw [show n-r = (n-(r+1))+1 by omega];ring

theorem shiftJoin {n m j c r : ℕ} (h : c<n) :
    ix n m j c r = ix n m j (c+1) r + (n+1)*(n+1) := by
  unfold ix
  rw [show n-c = (n-(c+1))+1 by omega];ring

theorem single {n m j c r : ℕ} (t : Tick) (Q : ℕ[X]) (h : j+c+r<n) :
    (atom n t * Q).coeff (ix n m j c r) =
      t.idle * Q.coeff (ix n m j c r) + t.fresh * Q.coeff (ix n m j c (r+1)) +
      t.joins * Q.coeff (ix n m j (c+1) r) + t.select * Q.coeff (ix n m (j+1) c r) := by
  simp only [atom,add_mul,mul_assoc,coeff_add,coeff_C_mul]
  have hz : ix n m j c r = ix n m (j+1) c r + 1 := by unfold ix;omega
  have fresh : (Polynomial.X^(n+1)*Q).coeff (ix n m j c r) = Q.coeff (ix n m j c (r+1)) := by
    rw [shiftFresh (show r<n by omega),coeff_X_pow_mul]
  have joins : (Polynomial.X^((n+1)*(n+1))*Q).coeff (ix n m j c r) = Q.coeff (ix n m j (c+1) r) := by
    rw [shiftJoin (show c<n by omega),coeff_X_pow_mul]
  have sel : (Polynomial.X^1*Q).coeff (ix n m j c r) = Q.coeff (ix n m (j+1) c r) := by
    rw [hz,coeff_X_pow_mul]
  rw [fresh,← Nat.add_mul n 1 (n+1),joins,sel]

theorem seriesAt {n m j c r : ℕ} (T : ℕ → ℕ → ℕ) (L : List Tick) (hm : m≤n)
    (h : j+c+r+L.length≤n) :
    (series n m T L).coeff (ix n m j c r) =
      if j ≤ m then tickRun T L (m-j) c r else 0 := by
  induction L generalizing j c r with
  | nil =>
    rw [series,terminalAt T hm (by simpa using h)]
    by_cases lt : j < m
    · simp [tickRun,lt.ne,show m-j ≠ 0 by omega]
    by_cases eq : j=m
    · subst j;simp [tickRun]
    simp [eq,show ¬j ≤ m by omega]
  | cons t L ih =>
    rw [List.length_cons] at h
    rw [series,single _ _ (by omega),ih (by omega),ih (by omega),ih (by omega),ih (by omega)]
    by_cases lt : j < m
    · rw [if_pos lt.le,if_pos lt.le,if_pos lt.le,if_pos (show j+1 ≤ m by omega),if_pos lt.le]
      change _ = tickStep t (tickRun T L) (m-j) c r
      rw [tickStep,if_neg (by omega),Nat.sub_sub]
    by_cases eq : j=m
    · subst j
      simp [tickRun,tickStep]
    simp [show ¬j ≤ m by omega,show ¬j+1 ≤ m by omega]
#print axioms seriesAt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.Packed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.Packed
open Finset Polynomial _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem fieldDiv (B v i : ℕ) : Radix.unpack B v i=v/B^i%B := by
  induction i generalizing v with
  | zero => simp [Radix.unpack]
  | succ i ih => rw [Radix.unpack,ih,Nat.div_div_eq_div_mul,pow_succ']

theorem recover (Q : ℕ[X]) (R d : ℕ) (small : Q.eval 1 < R) :
    (Q.eval R/R^d)%R = Q.coeff d := by
  let lim := Q.natDegree+d+1
  have h : Q.natDegree<lim := by unfold lim;omega
  have e : Q.eval R=Radix.encode R lim Q.coeff := eval_eq_sum_range' h R
  have cap : ∀ i<lim, Q.coeff i<R := by
    rw [eval_eq_sum_range' h] at small
    simp only [one_pow,mul_one] at small
    intro i hi
    exact (single_le_sum (f:=Q.coeff) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans_lt small
  rw [←fieldDiv,e]
  exact Radix.extract R (lt_of_le_of_lt (Nat.zero_le _) small) lim _ cap d (by unfold lim;omega)

def packedEnd (n m B : ℕ) (T : ℕ → ℕ → ℕ) :=
  ∑ a ∈ range (n-m+1), ∑ b ∈ range (n-m-a+1), T a b * B^(ix n 0 0 a b)

def advance (n B : ℕ) (t : Tick) (z : ℕ) :=
  t.idle*z+t.fresh*z*B^(n+1)+t.joins*z*B^((n+1)*(n+1))+t.select*z*B

theorem evalEnd (n m B : ℕ) (T : ℕ → ℕ → ℕ) :
    (terminalPoly n m T).eval B = packedEnd n m B T := by
  simp [terminalPoly,packedEnd,eval_finsetSum]

theorem evalSeries (n m B : ℕ) (T : ℕ → ℕ → ℕ) (L : List Tick) :
    (series n m T L).eval B = L.foldr (advance n B) (packedEnd n m B T) := by
  induction L with
  | nil => exact evalEnd ..
  | cons t L ih =>
    rw [series,eval_mul,ih,List.foldr_cons]
    simp only [atom,eval_add,eval_mul,eval_pow,eval_C,eval_X,pow_one,advance]
    ring

theorem recoverTick (n m B : ℕ) (T : ℕ → ℕ → ℕ) (L : List Tick) (hm : m≤n)
    (len : L.length≤n) (cap : L.foldr (advance n 1) (packedEnd n m 1 T) < B) :
    L.foldr (advance n B) (packedEnd n m B T) / B^(ix n m 0 0 0) % B = tickRun T L m 0 0 := by
  rw [←evalSeries] at cap ⊢
  rw [recover _ _ _ cap,seriesAt _ _ hm (by simpa using len)]
  simp

def sparse (n W : ℕ) (t : Tick) (z : ℕ) :=
  t.idle*z + ((t.fresh*z) <<< (W*(n+1))) + ((t.joins*z) <<< (W*((n+1)*(n+1)))) + ((t.select*z) <<< W)

theorem sparseEq (n W : ℕ) : sparse n W = advance n (2^W) := by
  funext t z
  simp only [sparse,Nat.shiftLeft_eq,pow_mul,advance]

def quick (n m W : ℕ) (L : List Tick) (endData : ℕ) :=
  (L.foldr (sparse n W) endData >>> (W*ix n m 0 0 0)) % 2^W

theorem quickEq (n m W : ℕ) (T : ℕ → ℕ → ℕ) (L : List Tick) (hm : m≤n)
    (len : L.length≤n) (cap : L.foldr (advance n 1) (packedEnd n m 1 T) < 2^W) :
    quick n m W L (packedEnd n m (2^W) T) = tickRun T L m 0 0 := by
  rw [quick,sparseEq,Nat.shiftRight_eq_div_pow,pow_mul]
  exact recoverTick n m _ T L hm len cap

#print axioms quickEq
#print axioms recoverTick
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.Packed

import Uniform2754OrdinaryHistoryPermanent
import Uniform2754OutsideTripleHistoricalOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
noncomputable section
open Finset
set_option maxHeartbeats 900000

def F (f : ℕ → ℚ) (n : ℕ) := ∏ i ∈ range n, f i
def G (f : ℕ → ℚ) (n : ℕ) := f n ^ n / F f n

theorem separate (f : ℕ → ℚ) (p : ∀ i,0 < f i) (m : Monotone f) (d r : ℕ) :
    f r ^ d ≤ F f d * G f r := by
  have hp (n) : 0 < F f n := prod_pos fun i _ => p i
  unfold G
  rw [←mul_div_assoc,le_div_iff₀ (hp r)]
  rcases le_total r d with l|l
  · induction d, l using Nat.le_induction with
    | base => exact le_of_eq (mul_comm ..)
    | succ n hn ih =>
      rw [pow_succ,show F f (n+1) = F f n * f n by exact prod_range_succ f n,
        mul_right_comm,mul_right_comm (F f n)]
      exact mul_le_mul ih (m hn) (p _).le (mul_nonneg (hp _).le (pow_nonneg (p _).le _))
  generalize e : f r = x
  have px := e ▸ p r
  have l' : ∀ i < r, f i ≤ x := fun i hi => (m hi.le).trans_eq e
  clear e
  induction r, l using Nat.le_induction with
  | base => exact le_of_eq (mul_comm ..)
  | succ n hn ih =>
    rw [pow_succ,show F f (n+1) = F f n * f n by exact prod_range_succ f n,
      ←mul_assoc,←mul_assoc]
    exact mul_le_mul (ih (fun i hi => l' i (by omega))) (l' n (by omega)) (p _).le
      (mul_nonneg (hp _).le (pow_nonneg px.le _))

def rate (q a i : ℕ) : ℚ := 1 + (a:ℚ)*i/q
theorem atSlot (q a d r : ℕ) :
    rate q a r ^ d ≤ F (rate q a) d * G (rate q a) r := by
  apply separate
  · intro i; unfold rate; positivity
  intro i j h
  unfold rate
  gcongr

def requests (q d : ℕ) := F (rate q 3) d * F (rate q 1) d
def sendRelease (q r : ℕ) := G (rate q 3) r
def anyRelease (q r : ℕ) := G (rate q 1) r

theorem invoice {q : ℕ} (hq : 0 < q) (d m n : ℕ) :
    ((q:ℚ)+3*m+n)^d ≤ q^d * requests q d * sendRelease q m * anyRelease q n := by
  have a : (q:ℚ)+3*m+n ≤ q * (rate q 3 m * rate q 1 n) := by
    unfold rate
    push_cast
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) m) (Nat.cast_nonneg (α:=ℚ) n)]
  apply (pow_le_pow_left₀ (by positivity) a d).trans
  rw [mul_pow,mul_pow]
  have t := atSlot q 3 d m
  have u := atSlot q 1 d n
  have h := mul_le_mul t u (by unfold rate; positivity)
    (le_trans (by unfold rate; positivity) t)
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ q^d)).trans_eq ?_
  unfold requests sendRelease anyRelease
  ring
end
noncomputable section
open Finset
set_option maxHeartbeats 1200000

/-- The two lag maps can wrap around the ends of a padded time axis.
The release count at each source is paid once for each lag. -/
theorem schedule {I : Type} [Fintype I] {q : ℕ} (hq : 0 < q)
    (d r : I → ℕ) (s t : Equiv.Perm I)
    (w : ∀ i, Fin (d i) → Fin q → ℚ)
    (S : ∀ i, Finset (Fin (d i) → Fin q))
    (pos : ∀ i a h, 0 ≤ w i a h)
    (rows : ∀ i a, (∑ h,w i a h) ≤ (q:ℚ)+3*r (s i)+r (t i)) :
    (∏ i, ∑ f ∈ S i, ∏ a,w i a (f a)) ≤
      ∏ i, (q:ℚ)^d i * requests q (d i) * sendRelease q (r i) * anyRelease q (r i) := by
  have h (i) := (Historical.offer (r (s i)) (r (t i)) (w i) (S i)
    (pos i) (rows i)).trans (invoice hq _ _ _)
  apply (prod_le_prod (s:=univ) (fun i _ =>
    sum_nonneg (fun f _ => prod_nonneg (fun a _ => pos i a (f a)))) (fun i _ => h i)).trans_eq
  simp only [prod_mul_distrib]
  rw [Equiv.prod_comp s (fun i => sendRelease q (r i)),
    Equiv.prod_comp t (fun i => anyRelease q (r i))]

theorem Fpos (q a n : ℕ) : 0 < F (rate q a) n := by
  apply prod_pos
  intro i _
  unfold rate
  positivity

theorem Gpos (q a n : ℕ) : 0 < G (rate q a) n := by
  apply div_pos _ (Fpos ..)
  unfold rate
  positivity

theorem Gstep {a q : ℕ} (ha : 0 < a) (hq : 0 < q) (n : ℕ) :
    G (rate q a) (n+1) = G (rate q a) n * (1+1/((q:ℚ)/a+n))^(n+1) := by
  have p : 0 < rate q a n := by unfold rate; positivity
  have u : rate q a (n+1) / rate q a n = 1 + 1/((q:ℚ)/a+n) := by
    unfold rate
    push_cast
    field_simp
    ring
  rw [←u,div_pow,G,G,show F (rate q a) (n+1) = F (rate q a) n * rate q a n
      from prod_range_succ _ _,pow_succ (rate q a n)]
  have z := Fpos q a n
  field_simp
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age

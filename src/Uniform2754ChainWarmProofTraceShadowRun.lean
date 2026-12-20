import Uniform2754ChainWarmProofTraceShadowExpand
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

namespace WarmCore.Intake.Shadow

open Finset

/-- Offset d means degree s+d. Degrees above N vanish at every supported load. -/
def evalK (N : ℕ) (p : ℚ) (q s : ℕ) (K : ℕ → ℚ) : ℚ :=
  p ^ q * ∑ d ∈ range (N+1), K d * (q.descFactorial (s+d) : ℚ)

/-- One incoming term. The drop is the old c minus the degree taken from its
two flag factors. The scale includes the arrival ratio to power j divided by j!. -/
structure Edge (r : ℕ) where
  s : ℕ
  j : ℕ
  drop : ℕ
  balance : r + drop = s + j
  scale : ℚ
  nonneg : 0 ≤ scale

variable {r : ℕ}

def pushK (N : ℕ) (e : Edge r) (K : ℕ → ℚ) (u : ℕ) : ℚ :=
  ∑ d ∈ range (N+1), ∑ l ∈ range (d+1),
    if u = e.drop + d - l then
      K d * ((d.choose l * e.j.choose l * l.factorial : ℕ) : ℚ) * e.scale
    else 0

theorem pushK_nonneg (N : ℕ) (e : Edge r) {K : ℕ → ℚ} (h : ∀ d, 0 ≤ K d)
    (u : ℕ) : 0 ≤ pushK N e K u := by
  apply sum_nonneg
  intro d _
  apply sum_nonneg
  intro l _
  split
  · exact mul_nonneg (mul_nonneg (h d) (Nat.cast_nonneg _)) e.nonneg
  · exact le_rfl

private theorem collect_degree {N q : ℕ} (hq : q ≤ N) (v : ℕ) (a : ℚ) :
    (∑ u ∈ range (N+1), (if u = v then a else 0) * (q.descFactorial (r+u) : ℚ))
      = a * (q.descFactorial (r+v) : ℚ) := by
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_range]
  split
  · rfl
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero]

theorem eval_push {N q : ℕ} (hq : q ≤ N) (p : ℚ) (e : Edge r) (K : ℕ → ℚ) :
    evalK N p q r (pushK N e K) =
      evalK N p q e.s K * (((q-e.s).choose e.j * e.j.factorial : ℕ) : ℚ) * e.scale := by
  unfold evalK pushK
  simp only [sum_mul]
  rw [sum_comm, mul_assoc, mul_assoc]
  congr 1
  rw [sum_mul]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  simp only [collect_degree hq]
  rw [← mul_assoc, mul_assoc (K d), ← Nat.cast_mul, arrival_expand, Nat.cast_sum,
    Finset.mul_sum, sum_mul]
  apply sum_congr rfl
  intro l hl
  have hb := e.balance
  have hl' := mem_range.mp hl
  rw [show r + (e.drop + d - l) = e.s + d + e.j - l by omega]
  push_cast
  ring

#print axioms eval_push

/-- Each output row gathers finitely many incoming terms. Repeated sources
are allowed, for example for distinct decompositions of the same R-degree. -/
structure Row (σ : Type) (size : σ → ℕ) (y : σ) where
  count : ℕ
  source : ℕ → σ
  edge : ℕ → Edge (size y)
  fits : ∀ i, (edge i).s = size (source i)

variable {σ : Type} {size : σ → ℕ} {y : σ}

def Row.nextK (R : Row σ size y) (N : ℕ) (K : σ → ℕ → ℚ) (u : ℕ) : ℚ :=
  ∑ i ∈ range R.count, pushK N (R.edge i) (K (R.source i)) u

def Row.applyQ (R : Row σ size y) (q : ℕ) (W : σ → ℚ) : ℚ :=
  ∑ i ∈ range R.count, W (R.source i) *
    ((((q - (R.edge i).s).choose (R.edge i).j) * (R.edge i).j.factorial : ℕ) : ℚ) *
    (R.edge i).scale

theorem Row.nextK_nonneg (R : Row σ size y) (N : ℕ) {K : σ → ℕ → ℚ}
    (h : ∀ x d, 0 ≤ K x d) (u : ℕ) : 0 ≤ R.nextK N K u :=
  sum_nonneg fun i _ => pushK_nonneg N _ (h (R.source i)) u

theorem Row.eval_nextK (R : Row σ size y) {N q : ℕ} (hq : q ≤ N) (p : ℚ)
    (K : σ → ℕ → ℚ) :
    evalK N p q (size y) (R.nextK N K) =
      R.applyQ q (fun x => evalK N p q (size x) (K x)) := by
  unfold evalK nextK applyQ
  simp only [sum_mul]
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simpa only [R.fits, evalK] using eval_push hq p (R.edge i) (K (R.source i))

/-- The coefficients are computed once for the entire range of loads. -/
def formalRun (rows : ℕ → (x : σ) → Row σ size x) (N : ℕ) (seed : σ → ℕ → ℚ) :
    ℕ → σ → ℕ → ℚ
  | 0 => seed
  | n+1 => fun x => (rows n x).nextK N (formalRun rows N seed n)

def idealRun (rows : ℕ → (x : σ) → Row σ size x) (q : ℕ) (start : σ → ℚ) :
    ℕ → σ → ℚ
  | 0 => start
  | n+1 => fun x => (rows n x).applyQ q (idealRun rows q start n)

theorem formalRun_nonneg (rows : ℕ → (x : σ) → Row σ size x) (N : ℕ)
    {seed : σ → ℕ → ℚ} (hs : ∀ x d, 0 ≤ seed x d) (n : ℕ) :
    ∀ x d, 0 ≤ formalRun rows N seed n x d := by
  induction n with
  | zero => exact hs
  | succ n ih => exact fun x => (rows n x).nextK_nonneg N ih

theorem eval_formalRun (rows : ℕ → (x : σ) → Row σ size x) {N q : ℕ} (hq : q ≤ N)
    (p : ℚ) (seed : σ → ℕ → ℚ) (n : ℕ) :
    (fun x => evalK N p q (size x) (formalRun rows N seed n x)) =
      idealRun rows q (fun x => evalK N p q (size x) (seed x)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [idealRun, ← ih, formalRun]
    exact (rows n x).eval_nextK hq p _

#print axioms formalRun_nonneg
#print axioms eval_formalRun

end WarmCore.Intake.Shadow

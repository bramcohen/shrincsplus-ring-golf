import Alias29ColumnDraws
import Uniform2752ReaderPositiveDraw

/-! Finite weights of the reader posterior. See ReaderPosteriorStatements2752. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open _root_.Alias29.Digest (Answer)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab)
open Uniform2752.Reader.Prep (Draw)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def unifFiberWt (dec : BitVec 256 → Option Answer) (o : Option Answer)
    (w : BitVec 256) : ℚ :=
  let support := univ.filter (fun v => dec v = o)
  if support.Nonempty then
    if dec w = o then (support.card : ℚ)⁻¹ else 0
  else (Fintype.card (BitVec 256) : ℚ)⁻¹

theorem unifFiberWt_nonneg (dec : BitVec 256 → Option Answer)
    (o : Option Answer) (w : BitVec 256) :
    0 ≤ unifFiberWt dec o w := by
  unfold unifFiberWt
  split
  · split <;> positivity
  · positivity

theorem unifFiberWt_sum_one (dec : BitVec 256 → Option Answer)
    (o : Option Answer) :
    (∑ w : BitVec 256, unifFiberWt dec o w) = 1 := by
  by_cases live : (univ.filter (fun v => dec v = o)).Nonempty
  · simp only [unifFiberWt, if_pos live]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_inv_cancel₀
    exact_mod_cast (Finset.card_pos.mpr live).ne'
  · simp only [unifFiberWt, if_neg live, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    apply mul_inv_cancel₀
    exact_mod_cast (Fintype.card_pos (α := BitVec 256)).ne'

def sfWeight (dec : BitVec 256 → Option Answer) (fib : FibTab) : ℚ :=
  ∏ k : (Salt × Message) × Option Answer, unifFiberWt dec k.2 (fib k)

theorem sfWeight_nonneg (dec : BitVec 256 → Option Answer) (fib : FibTab) :
    0 ≤ sfWeight dec fib := by
  exact Finset.prod_nonneg fun k _ => unifFiberWt_nonneg dec k.2 (fib k)

theorem sfWeight_sum_one (dec : BitVec 256 → Option Answer) :
    (∑ fib : FibTab, sfWeight dec fib) = 1 := by
  unfold sfWeight
  rw [← Fintype.prod_sum (fun k : (Salt × Message) × Option Answer =>
    unifFiberWt dec k.2)]
  simp only [unifFiberWt_sum_one, Finset.prod_const_one]

def sfDraw (dec : BitVec 256 → Option Answer) : Draw :=
  Draw.support ⟨sfWeight dec, sfWeight_nonneg dec, sfWeight_sum_one dec⟩

private def posteriorFactor (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256)
    (k : (Salt × Message) × Option Answer) (w : BitVec 256) : ℚ :=
  if k.2 = dec (words k.1) then
    if w = words k.1 then 1 else 0
  else unifFiberWt dec k.2 w

private theorem posteriorFactor_nonneg (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256)
    (k : (Salt × Message) × Option Answer) (w : BitVec 256) :
    0 ≤ posteriorFactor dec words k w := by
  unfold posteriorFactor
  split
  · split <;> positivity
  · exact unifFiberWt_nonneg dec k.2 w

private theorem posteriorFactor_sum_one (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256)
    (k : (Salt × Message) × Option Answer) :
    (∑ w : BitVec 256, posteriorFactor dec words k w) = 1 := by
  by_cases observed : k.2 = dec (words k.1)
  · simp [posteriorFactor, observed]
  · simp only [posteriorFactor, if_neg observed, unifFiberWt_sum_one]

def posteriorWt (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) (fib : FibTab) : ℚ :=
  ∏ k : (Salt × Message) × Option Answer, posteriorFactor dec words k (fib k)

theorem posteriorWt_nonneg (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) (fib : FibTab) :
    0 ≤ posteriorWt dec words fib := by
  exact Finset.prod_nonneg fun k _ => posteriorFactor_nonneg dec words k (fib k)

theorem posteriorWt_sum_one (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) :
    (∑ fib : FibTab, posteriorWt dec words fib) = 1 := by
  unfold posteriorWt
  rw [← Fintype.prod_sum (posteriorFactor dec words)]
  simp only [posteriorFactor_sum_one, Finset.prod_const_one]

#print axioms unifFiberWt_nonneg
#print axioms unifFiberWt_sum_one
#print axioms sfWeight_nonneg
#print axioms sfWeight_sum_one
#print axioms sfDraw
#print axioms posteriorWt_nonneg
#print axioms posteriorWt_sum_one
end
end Uniform2752.Reader.ConcreteKernel

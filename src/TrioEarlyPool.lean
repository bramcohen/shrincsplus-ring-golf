import TrioEarlySites
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
abbrev Batch (q : ℕ) := Fin q → Draw
structure Rates where
  p : ℚ
  m : ℚ
  raw : ℚ
  alt : ℚ
  fixed : ℚ
  other : ℚ
structure Sound (r : Rates) : Prop where
  p : 0 ≤ r.p
  m : 0 ≤ r.m
  raw : 0 ≤ r.raw
  alt : 0 ≤ r.alt
  fixed : 0 ≤ r.fixed
  other : 0 ≤ r.other
variable {q : ℕ}
structure Pool (q : ℕ) where
  A : Fin q → Draw → ℚ
  V : Fin q → Draw → ℚ
  T : Fin q → Draw → ℚ
  F : Fin q → Batch q → ℚ
  E : Fin q → Fin q → Batch q → ℚ
def seen (r : Rates) (n f : ℚ) := f*r.fixed+(n-1)*r.alt*r.other
def firstMoment (r : Rates) (n f : ℚ) := n*(r.p+seen r n f)
def crossMoment (r : Rates) (n f : ℚ) :=
    r.p^2 + 2*(seen r n f*r.raw + r.m*r.alt*r.other)
def secondMoment (r : Rates) (n f : ℚ) :=
    n*(r.p+(2*r.m-1)*seen r n f) + n*(n-1)*crossMoment r n f
structure Fits (S : Finset (Fin q)) (r : Rates) (P : Pool q) : Prop where
  nn : Sound r
  size : 1 ≤ r.m
  main : ∀ j ∈ S, umean Draw (P.A j) ≤ r.p
  raw : ∀ j ∈ S, umean Draw (P.V j) ≤ r.raw
  alt : ∀ j ∈ S, umean Draw (P.T j) ≤ r.alt
  pos : ∀ j ∈ S, ∀ d, 0 ≤ P.A j d ∧ 0 ≤ P.V j d ∧ P.V j d ≤ r.m ∧ 0 ≤ P.T j d
  value : ∀ j ∈ S, ∀ x, P.A j (x j) ≤ P.F j x ∧ P.F j x ≤ P.V j (x j)
  diag : ∀ j ∈ S, ∀ x, (P.F j x)^2 ≤ P.A j (x j) + (2*r.m-1)*(P.F j x-P.A j (x j))
  cover : ∀ j ∈ S, ∀ x, P.F j x-P.A j (x j) ≤ ∑ k ∈ univ.erase j, P.E j k x
  nonneg : ∀ j ∈ S, ∀ k, k ≠ j → ∀ x, 0 ≤ P.E j k x
  fixed : ∀ j ∈ S, ∀ k ∉ S, ∀ x, umean Draw (fun d => P.E j k (Function.update x j d)) ≤ r.fixed
  other : ∀ j ∈ S, ∀ k ∈ S, k≠j → ∀ x, umean Draw (fun d => P.E j k (Function.update x k d)) ≤
    r.other * P.T j (x j)
theorem coordAvg (j : Fin q) (f : Draw → ℚ) :
    umean (Batch q) (fun x => f (x j)) = umean Draw f := by
  rw [redraw j]
  simp only [Function.update_self,umean_const]
theorem coordProd (j k : Fin q) (ne : j≠k) (f g : Draw → ℚ) :
    umean (Batch q) (fun x => f (x j)*g (x k)) = umean Draw f * umean Draw g := by
  rw [redraw j]
  simp only [Function.update_self,Function.update_of_ne (Ne.symm ne),umean_mul_right,umean_mul_left,coordAvg]
variable {S : Finset (Fin q)} {r : Rates} {P : Pool q}
theorem extraCost (h : Fits S r P) (j : Fin q) (hj : j ∈ S)
    (i : Fin q) (g : Draw → ℚ) (M : ℚ) (gm : 0 ≤ M)
    (hg : ∀ d, 0 ≤ g d ∧ g d ≤ M) (hi : i=j → ∀ d, g d=1) :
    umean (Batch q) (fun x => (P.F j x-P.A j (x j))*g (x i)) ≤
    seen r S.card Sᶜ.card * umean Draw g + (if i=j then 0 else M*r.alt*r.other) := by
  have pos : 0 ≤ umean Draw g := umean_nonneg fun x => (hg x).1
  have alt : 0 ≤ umean Draw (P.T j) := umean_nonneg fun x => (h.pos j hj x).2.2.2
  have stable (x : Batch q) (d : Draw) : g ((Function.update x j d) i)=g (x i) := by
    by_cases e : i=j
    · simp only [hi e]
    rw [Function.update_of_ne e]
  have mixAlt :
      umean (Batch q) (fun x => P.T j (x j)*g (x i)) ≤ r.alt*umean Draw g := by
    by_cases e : i=j
    · rw [show g=(fun _ => (1:ℚ)) from funext (hi e)]
      simpa only [umean_const,mul_one,coordAvg] using h.alt j hj
    rw [coordProd j i (Ne.symm e)]
    exact mul_le_mul_of_nonneg_right (h.alt j hj) pos
  let extra (k : Fin q) := if i=k then M*r.alt*r.other else 0
  have basic : 0 ≤ M*r.alt*r.other := mul_nonneg (mul_nonneg gm h.nn.alt) h.nn.other
  have each (k : Fin q) (hk : k ∈ univ.erase j) :
      umean (Batch q) (fun x => P.E j k x*g (x i)) ≤
      (if k ∈ S then r.alt*r.other else r.fixed)*umean Draw g + extra k := by
    have ne := (mem_erase.mp hk).1
    have nn : 0 ≤ extra k := by unfold extra; split <;> first | assumption | exact le_rfl
    by_cases he : k ∈ S
    · rw [if_pos he]
      by_cases eq : i=k
      · apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (mul_nonneg h.nn.alt h.nn.other) pos))
        unfold extra
        rw [if_pos eq]
        apply le_trans (umean_mono fun x => mul_le_mul_of_nonneg_left (hg (x i)).2 (h.nonneg j hj k ne x)) _
        rw [umean_mul_right,redraw k]
        have up := (umean_mono (h.other j hj k he ne)).trans (show
            umean (Batch q) (fun x => r.other*P.T j (x j)) ≤ r.other*r.alt by
            rw [umean_mul_left,coordAvg]
            exact mul_le_mul_of_nonneg_left (h.alt j hj) h.nn.other)
        exact (mul_le_mul_of_nonneg_right up gm).trans (le_of_eq (by ring))
      apply le_trans _ (le_add_of_nonneg_right nn)
      rw [redraw k]
      simp only [Function.update_of_ne eq,umean_mul_right]
      apply (umean_mono fun x => mul_le_mul_of_nonneg_right (h.other j hj k he ne x) (hg (x i)).1).trans
      simp only [mul_assoc,umean_mul_left]
      exact (mul_le_mul_of_nonneg_left mixAlt h.nn.other).trans (le_of_eq (by ring))
    rw [if_neg he,redraw j]
    simp only [stable,umean_mul_right]
    apply (umean_mono fun x => mul_le_mul_of_nonneg_right (h.fixed j hj k he x) (hg (x i)).1).trans
    rw [umean_mul_left,coordAvg]
    exact le_add_of_nonneg_right nn
  apply (umean_mono fun x => mul_le_mul_of_nonneg_right (h.cover j hj x) (hg (x i)).1).trans
  simp only [sum_mul,umean_sum]
  apply (sum_le_sum each).trans
  have er : ((univ.erase j).filter fun k => k ∈ S) = S.erase j := by ext; simp
  have co : ((univ.erase j).filter fun k => k ∉ S) = Sᶜ := by
    ext k
    simp
    exact fun hk e => hk (e.symm ▸ hj)
  rw [sum_add_distrib,←sum_mul,sum_ite,er,co,sum_const,sum_const,card_erase_of_mem hj,
      nsmul_eq_mul,Nat.cast_sub (card_pos.mpr ⟨j,hj⟩)]
  simp only [extra,sum_ite_eq,mem_erase,mem_univ,and_true,nsmul_eq_mul,seen,Nat.cast_one]
  by_cases e : i=j <;> simp only [e,ne_eq,not_true_eq_false,if_true,if_false,not_false_eq_true] <;> exact le_of_eq (by ring)
#print axioms extraCost
end Early
end Window
end
end Short2755.Primary.TrioCross

import Uniform2754SmallWide
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000

namespace Forward.RoundedRates.Send
namespace Sleep.Promotion
open Polynomial

def indeterminate : ℕ[X] := Polynomial.X

def old (N x y : ℕ) : ℕ[X] :=
  (1+4*indeterminate)^y * (1+2*indeterminate)^(x-y) * (1+indeterminate)^(N-x)

def covers (p q : ℕ[X]) : Prop := ∃ t,q=p+t

theorem coversCoeff {p q : ℕ[X]} (h : covers p q) (i : ℕ) : p.coeff i ≤ q.coeff i := by
  obtain ⟨t,rfl⟩ := h
  simp

theorem extend {p q r s : ℕ[X]} (h : covers p q) (g : covers r (p*s)) :
    covers r (q*s) := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨u,hu⟩ := g
  exact ⟨u+t*s,by rw [add_mul,hu,add_assoc]⟩

theorem weak (N x y : ℕ) (hx : x≤N) (hy : y≤x) :
    covers (old N (min N (x+1)) y) (old N x y*(1+indeterminate)) := by
  by_cases h : x<N
  · rw [min_eq_right h]
    unfold old
    rw [show x+1-y=x-y+1 by omega, show N-x=N-(x+1)+1 by omega,pow_succ,pow_succ]
    refine ⟨(1+4*indeterminate)^y * (1+2*indeterminate)^(x-y) * (1+indeterminate)^(N-(x+1)) * indeterminate^2,by ring⟩
  rw [show min N (x+1)=x by omega]
  exact ⟨old N x y * indeterminate,by ring⟩

theorem strong (N x y : ℕ) (hx : x≤N) (hy : y≤x) :
    covers (old N (min N (x+1)) (min N (y+1))) (old N x y*(1+3*indeterminate)) := by
  by_cases h : x<N
  · rw [min_eq_right h,min_eq_right (show y+1≤N by omega)]
    unfold old
    rw [show x+1-(y+1)=x-y by omega,show N-x=N-(x+1)+1 by omega,pow_succ,pow_succ]
    refine ⟨(1+4*indeterminate)^y * (1+2*indeterminate)^(x-y) * (1+indeterminate)^(N-(x+1)) * (3*indeterminate^2),by ring⟩
  rw [show min N (x+1)=x by omega]
  by_cases e : y<x
  · rw [min_eq_right (show y+1≤N by omega)]
    unfold old
    rw [show x-y=x-(y+1)+1 by omega,pow_succ,pow_succ]
    refine ⟨(1+4*indeterminate)^y * (1+2*indeterminate)^(x-(y+1)) * (1+indeterminate)^(N-x) * (indeterminate+6*indeterminate^2),by ring⟩
  rw [show min N (y+1)=y by omega]
  exact ⟨old N x y * (3*indeterminate),by ring⟩

theorem reserveStrong (N x y b : ℕ) (hx : x≤N) (hy : y≤x) :
    covers (old N (min N (x+b)) (min N (y+b))) (old N x y*(1+3*indeterminate)^b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero,min_eq_right hx,min_eq_right (show y≤N by omega),pow_zero,mul_one]
    exact ⟨0,(add_zero _).symm⟩
  | succ b ih =>
    rw [pow_succ,←mul_assoc,show min N (x+(b+1))=min N (min N (x+b)+1) by omega,
      show min N (y+(b+1))=min N (min N (y+b)+1) by omega]
    exact extend ih (strong _ _ _ (by omega) (by omega))

theorem reserve (N x y a b : ℕ) (hx : x≤N) (hy : y≤x) :
    covers (old N (min N (x+a+b)) (min (min N (x+a+b)) (y+b)))
      (old N x y*(1+3*indeterminate)^b*(1+indeterminate)^a) := by
  rw [show min (min N (x+a+b)) (y+b)=min N (y+b) by omega]
  induction a with
  | zero => simpa using reserveStrong N x y b hx hy
  | succ a ih =>
    rw [pow_succ,←mul_assoc,show min N (x+(a+1)+b)=min N (min N (x+a+b)+1) by omega]
    exact extend ih (weak _ _ _ (by omega) (by omega))

#print axioms reserve

import Uniform2754CarrierTransport
import Uniform2754CarrierShiftFiber
import Mathlib.Algebra.Polynomial.Roots

/-! Interpret a coefficient of the one-step moment polynomial as the
physical input mass for a projected shift product. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Moments
open Finset Polynomial ShiftFiber _root_.Uniform2754.CarrierPacked
noncomputable section
set_option maxHeartbeats 1800000

def momentRow (A : Finset Census) (T : Table) (i h : ℕ) : ℚ[X] :=
  ∑ p ∈ A, if p.load=i+h then C (T p) * two p 0 else 0

theorem uses_eq (p : Census) (t : ℕ) :
    uses p t = (t.factorial : ℚ) * (two p 0).coeff t := by
  rw [coeff_two]
  simp [uses,tail,mul_ite]

theorem mass_eq (A : Finset Census) (T : Table) (i h t : ℕ) :
    mass A T i t h = (t.factorial : ℚ) * (momentRow A T i h).coeff t := by
  rw [momentRow,finsetSum_coeff,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  split
  · rw [coeff_C_mul,uses_eq]
    ring
  · simp

theorem row_eval (A : Finset Census) (T : Table) (i h : ℕ) (y : ℚ) :
    (momentRow A T i h).eval y =
      ∑ p ∈ A, if p.load=i+h then T p * one p y else 0 := by
  rw [momentRow,eval_finsetSum]
  refine sum_congr rfl fun p hp => ?_
  split
  · rw [eval_mul,eval_C,one_eval]
  · rw [eval_zero]

theorem scaled_mass (A : Finset Census) (T : Table) (i h : ℕ) (P : Polynomial ℕ) (s : ℚ)
    (repr : ∀ y : ℚ, substY y P = s * ∑ p ∈ A, if p.load=i+h then T p * one p y else 0)
    (t : ℕ) :
    s * mass A T i t h = (t.factorial : ℚ) * (P.coeff t : ℚ) := by
  have e : P.map (Nat.castRingHom ℚ) = C s * momentRow A T i h := by
    let _ : Infinite ℚ := Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective
    apply Polynomial.funext
    intro y
    rw [eval_map,eval_mul,eval_C,row_eval]
    exact repr y
  have g := congrArg (fun R : ℚ[X] => R.coeff t) e
  simp only [coeff_map,coeff_C_mul,Nat.coe_castRingHom] at g
  rw [mass_eq,mul_left_comm,← g]


open scoped Classical

def route (w : Block) (i h k u : ℕ) (G : ℕ → Prop) (t : ℕ) :=
  if i=w.survivors ∧ w.returns≤t ∧ t-w.returns≤w.departures ∧ w.k=k ∧
      i+h+increase w t=k+u ∧ G (w.marks-w.early+(h-t))
  then localFee false w t else 0

theorem routed (w : Block) (valid : w.valid) (i h k u : ℕ) (G : ℕ → Prop)
    (p : Census) (center : p.centers=i) (size : p.a+demand p=h)
    (j l : ℕ) (hj : j ≤ p.b) (hl : l ≤ p.c+p.d)
    (Z : Finset Census)
    (target : ∀ z, z ∈ Z ↔ z.centers=k ∧ z.load=k+u ∧ G (demand z))
    (y : ℚ) :
    (∑ z ∈ Z, advance false w p z j l * one z y) =
      route w i h k u G (j+l) * one (changed false w p j l) y := by
  have load : p.load=i+h := by
    unfold Census.load
    unfold demand at size
    omega
  have eq (a : admissible w p j l) : changed false w p j l ∈ Z ↔
      w.k=k ∧ i+h+increase w (j+l)=k+u ∧ G (w.marks-w.early+(h-(j+l))) := by
    rw [target,conservation valid a,load,demand_next w p hj hl,size,add_assoc (i+h)]
    rfl
  rw [route]
  split
  · rename_i guard
    obtain ⟨hc,hr,hd,good⟩ := guard
    have a : admissible w p j l := ⟨center.trans hc,hj,hl,hr,hd⟩
    rw [sum_eq_single_of_mem _ ((eq a).mpr good)]
    · rw [advance,if_pos ⟨a,rfl⟩]
    · intro z _ ne
      simp [advance,Ne.symm ne]
  · rename_i guard
    rw [zero_mul]
    refine sum_eq_zero fun z hz => ?_
    have no : ¬(admissible w p j l ∧ changed false w p j l=z) := by
      rintro ⟨a,rfl⟩
      exact guard ⟨center.symm.trans a.1,a.2.2.2.1,a.2.2.2.2,(eq a).mp hz⟩
    rw [advance,if_neg no,zero_mul]

def blockImage (A : Finset Census) (T : Table) (w : Block) : Table :=
  fun z => ∑ p ∈ A, T p * lane false w p z

theorem image_eval (A : Finset Census) (T : Table) (w : Block) (valid : w.valid)
    (i h k u : ℕ) (G : ℕ → Prop) (shape : ∀ p ∈ A, p.centers=i ∧ p.a+demand p=h)
    (Z : Finset Census) (target : ∀ z, z ∈ Z ↔ z.centers=k ∧ z.load=k+u ∧ G (demand z))
    (y : ℚ) :
    (∑ z ∈ Z, if z.load=k+u then blockImage A T w z * one z y else 0) =
      ∑ p ∈ A, T p * ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
        reuse p.b p.c p.d j l * route w i h k u G (j+l) * one (changed false w p j l) y := by
  trans ∑ z ∈ Z, blockImage A T w z * one z y
  · exact sum_congr rfl fun z hz => if_pos ((target z).mp hz).2.1
  simp only [blockImage,lane,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [← mul_sum,routed w valid i h k u G p (shape p hp).1 (shape p hp).2 j l
    (by simpa using hj) (by simpa using hl) Z target]

theorem image_mass (A : Finset Census) (T : Table) (w : Block) (valid : w.valid)
    (i h k u N : ℕ) (G : ℕ → Prop) (shape : ∀ p ∈ A, p.centers=i ∧ p.a+demand p=h)
    (bound : ∀ p ∈ A, demand p ≤ N)
    (Z : Finset Census) (target : ∀ z, z ∈ Z ↔ z.centers=k ∧ z.load=k+u ∧ G (demand z))
    (P : Bi) (weights : ℕ → Polynomial ℕ) (s r : ℚ)
    (hp : ∀ y, specialize y P = C s * (∑ p ∈ A, C (T p) * two p y))
    (hw : ∀ y, ∀ t ∈ range (N+1), substY y (weights t) =
      r * (route w i h k u G t * (1+y)^(w.marks-w.early) * (t.factorial : ℚ)))
    (t : ℕ) :
    s*r*mass Z (blockImage A T w) k t u = (t.factorial : ℚ) *
      ((_root_.Uniform2754.CarrierPacked.roll N P weights).coeff t : ℚ) := by
  apply scaled_mass
  intro y
  rw [image_eval A T w valid i h k u G shape Z target y]
  exact transport A T w y _ N bound P weights s r (hp y) (hw y)

#print axioms image_mass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Moments

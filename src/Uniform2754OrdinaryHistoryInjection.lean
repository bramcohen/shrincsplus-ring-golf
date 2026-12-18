import Uniform2754OrdinaryHistoryPermanent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
abbrev Probability := Fin 3 → ℚ

def charge (x : Column) : Probability :=
  ![(x.1:ℚ)/2048,(x.2.1:ℚ)/2048,(x.2.2:ℚ)/2048]

def endpoint (a c d bit y : ℕ) : Probability :=
  ![hit 1024 (d-a) y, hit 1025 (d-1) y, hit ((1024+2^c)*2+bit) (d-c-1) y]

def quoted (a c age : ℕ) (p : Probability) :=
  ∃ x ∈ choices a c (clip age), ∀ i,0 ≤ p i ∧ p i ≤ charge x i

theorem quotedPoint {a c age d bit y : ℕ}
    (h : valid a c) (lo : age ≤ d) (l : legal d bit y) :
    quoted a c age (endpoint a c d bit y) := by
  obtain ⟨x,hx,e,f,g⟩ := menuPoint h lo l
  refine ⟨x,hx,?_⟩
  intro i
  constructor
  · fin_cases i <;> simp [endpoint,hit] <;> positivity
  fin_cases i
  · exact (pointFee 1024 (d-a) y).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by norm_num))
  · exact (pointFee 1025 (d-1) y).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr f) (by norm_num))
  exact (pointFee ((1024+2^c)*2+bit) (d-c-1) y).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr g) (by norm_num))

def inj1 (p : Probability) := ∑ i,p i
def inj2 (p q : Probability) := ∑ i,∑ j,if i ≠ j then p i*q j else 0
def inj3 (p q r : Probability) :=
  ∑ i,∑ j,∑ k,if i ≠ j ∧ j ≠ k ∧ i ≠ k then p i*q j*r k else 0

theorem charge0 (x : Column) : charge x 0 = (x.1:ℚ)/2048 := rfl
theorem charge1 (x : Column) : charge x 1 = (x.2.1:ℚ)/2048 := rfl
theorem charge2 (x : Column) : charge x 2 = (x.2.2:ℚ)/2048 := rfl
theorem ne02 : (0 : Fin 3) ≠ 2 := by decide
theorem ne20 : (2 : Fin 3) ≠ 0 := by decide
theorem ne12 : (1 : Fin 3) ≠ 2 := by decide
theorem ne21 : (2 : Fin 3) ≠ 1 := by decide

attribute [local simp] charge0 charge1 charge2 ne02 ne20 ne12 ne21

theorem oneEq (x : Column) : inj1 (charge x) = (single x:ℚ)/2048 := by
  norm_num [inj1,Fin.sum_univ_three,single]
  ring

theorem twoEq (x y : Column) : inj2 (charge x) (charge y) = (pair x y:ℚ)/2048^2 := by
  norm_num [inj2,Fin.sum_univ_three,pair]
  ring

theorem threeEq (x y z : Column) :
    inj3 (charge x) (charge y) (charge z) = (permanent x y z:ℚ)/2048^3 := by
  norm_num [inj3,Fin.sum_univ_three,permanent]
  ring

variable {a c i j k : ℕ} {p q r : Probability}
theorem oneFee (hp : quoted a c i p) :
    inj1 p ≤ (top a c [i]:ℚ)/2048 := by
  obtain ⟨x,hx,e⟩ := hp
  rw [top]
  apply le_trans (b:=inj1 (charge x)) (sum_le_sum fun t _ => (e t).2)
  rw [oneEq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (peakGe hx _)) (by norm_num)

theorem twoFee (hp : quoted a c i p) (hq : quoted a c j q) :
    inj2 p q ≤ (top a c [i,j]:ℚ)/2048^2 := by
  obtain ⟨x,hx,e⟩ := hp
  obtain ⟨y,hy,f⟩ := hq
  apply le_trans (b:=inj2 (charge x) (charge y))
  · refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
    split
    · exact mul_le_mul (e s).2 (f t).2 (f t).1 ((e s).1.trans (e s).2)
    exact le_rfl
  rw [twoEq,top]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((peakGe hy (pair x)).trans (peakGe hx (fun v => peak (choices a c (clip j)) (pair v))))) (by norm_num)

theorem threeFee (hp : quoted a c i p) (hq : quoted a c j q) (hr : quoted a c k r) :
    inj3 p q r ≤ (top a c [i,j,k]:ℚ)/2048^3 := by
  obtain ⟨x,hx,e⟩ := hp
  obtain ⟨y,hy,f⟩ := hq
  obtain ⟨z,hz,g⟩ := hr
  apply le_trans (b:=inj3 (charge x) (charge y) (charge z))
  · refine sum_le_sum fun s _ => sum_le_sum fun t _ => sum_le_sum fun u _ => ?_
    split
    · have a := (e s).1.trans (e s).2
      exact mul_le_mul (mul_le_mul (e s).2 (f t).2 (f t).1 a) (g u).2 (g u).1
        (mul_nonneg a ((f t).1.trans (f t).2))
    exact le_rfl
  rw [threeEq,top]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Nat.cast_le.mpr
  apply le_trans _ (peakGe hx _)
  apply le_trans _ (peakGe hy _)
  exact peakGe hz _

#print axioms quotedPoint
#print axioms oneFee
#print axioms twoFee
#print axioms threeFee
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

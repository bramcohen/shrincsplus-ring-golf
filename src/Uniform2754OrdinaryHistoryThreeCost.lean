import Uniform2754OrdinaryHistoryPermanent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
section
open Finset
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

section
open Finset
open scoped Classical
def census : List (ℕ × ℕ × ℕ) :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,3,0),(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,2,0),(2,0,0),(2,0,1),(2,1,0),(3,0,0)]

def row (a c lag : ℕ) : List ℕ :=
  census.map fun p => top a c (calendarSlots lag p.1 p.2.1 p.2.2)

theorem fees010 : row 0 1 0 = [1,4,10,12,8,18,24,48,48,128,8,18,24,48,48,128,48,48,128,128] := by decide +kernel
theorem fees011 : row 0 1 1 = [1,3,6,6,8,16,16,48,48,128,8,16,16,48,48,128,48,48,128,128] := by decide +kernel
theorem fees012 : row 0 1 2 = [1,3,6,6,8,16,16,48,48,128,8,16,16,48,48,128,48,48,128,128] := by decide +kernel
theorem fees013 : row 0 1 3 = [1,3,6,6,5,10,10,14,14,16,8,16,16,28,28,32,48,48,64,128] := by decide +kernel
theorem fees100 : row 1 0 0 = [1,3,6,6,8,16,16,64,64,256,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees101 : row 1 0 1 = [1,3,6,6,8,16,16,64,64,256,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees102 : row 1 0 2 = [1,3,6,6,8,16,16,32,32,128,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees103 : row 1 0 3 = [1,3,6,6,4,8,8,12,12,16,8,16,16,32,32,64,64,64,128,256] := by decide +kernel
theorem fees110 : row 1 1 0 = [1,4,10,12,8,24,32,64,64,256,8,24,32,64,64,256,64,64,256,256] := by decide +kernel
theorem fees111 : row 1 1 1 = [1,3,6,6,8,16,16,64,64,256,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees112 : row 1 1 2 = [1,3,6,6,8,16,16,32,32,128,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees113 : row 1 1 3 = [1,3,6,6,6,12,12,16,16,32,8,16,16,32,32,64,64,64,128,256] := by decide +kernel

#print axioms fees113

end

open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
def far (s : Fin 3) : ℕ := if s=0 then 0 else 1
def near (s : Fin 3) : ℕ := if s=1 then 0 else 1

theorem shapes (s : Fin 3) : valid (far s) (near s) := by
  fin_cases s <;> norm_num [far,near,valid]

abbrev Names (n : ℕ) := Fin 3 × (Fin 3 ↪ Fin n)

variable {j n : ℕ} {k : Fin 3} {a : Bucket n} {r : Ticket}

def pins (j : ℕ) (k : Fin 3) (a : Bucket n) (r : Ticket) (v : Names n) :=
  let f := firstFrame k r j
  let p := Event.tapes k a
  fullAt j k n a r ∧
    f.marker p (j+1) (far v.1) 0 (v.2 0) ∧
    f.marker p (j+1) 1 1 (v.2 1) ∧
    f.marker p (j+1) (near v.1) (size (near v.1)) (v.2 2)

theorem named (h : shape j 3 k n a r) : ∃ v : Names n,pins j k a r v := by
  obtain ⟨t,x,y,z,⟨l,b,c,u,m⟩,hx,hy,hz,e,f,g⟩ := triplePhysical h
  have sel : ∃ s, far s=x.i ∧ near s=z.i := by
    rcases m with ⟨i,d⟩|⟨i,d⟩|⟨i,d⟩
    · exact ⟨0,i.symm,d.symm⟩
    · exact ⟨1,i.symm,d.symm⟩
    exact ⟨2,i.symm,d.symm⟩
  obtain ⟨s,fs,ns⟩ := sel
  let w : Fin 3 → Fin n := ![x.key,y.key,z.key]
  have inj : Function.Injective w := by
    intro i l p
    fin_cases i <;> fin_cases l
    · rfl
    · exact False.elim (e p)
    · exact False.elim (f p)
    · exact False.elim (e p.symm)
    · rfl
    · exact False.elim (g p)
    · exact False.elim (f p.symm)
    · exact False.elim (g p.symm)
    rfl
  refine ⟨(s,⟨w,inj⟩),t,?_,?_,?_⟩
  · rw [l,←fs] at hx
    exact hx
  · rw [b,c] at hy
    exact hy
  · rw [u,←ns] at hz
    exact hz

theorem namedCost (j : ℕ) (k : Fin 3) (n : ℕ) :
    occurrenceCost (shape j 3) k n ≤
      ∑ v : Names n,avg fun a : Bucket n => Load.unitCap k *
        avg (fun r : Ticket => Masks.ind (pins j k a r v)) := by
  rw [←Partial.sumAvg8]
  apply avgMono
  intro a
  rw [←mul_sum,←Partial.sumAvg8]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro r
  have nn (v) (_ : v ∈ univ) : 0 ≤ Masks.ind (pins j k a r v) := by
    unfold Masks.ind
    split <;> norm_num
  unfold Masks.ind
  split
  · rename_i h
    obtain ⟨v,hv⟩ := named h
    exact le_trans (if_pos hv).symm.le (single_le_sum nn (mem_univ v))
  exact sum_nonneg nn

#print axioms namedCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

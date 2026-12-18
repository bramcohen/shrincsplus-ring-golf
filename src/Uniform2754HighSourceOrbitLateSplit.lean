import Uniform2754HighSourceOrbitLatePlan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false
variable {n : ℕ}

abbrev Labels (n : ℕ) := Option (Fin n)
def pairDraw (n : ℕ) : (Labels n → Ticket) ≃ Bucket n × Ticket where
  toFun x := (fun j => x (some j),x none)
  invFun b a := a.elim b.2 b.1
  left_inv x := by funext a;cases a <;> rfl
  right_inv x := by rfl

structure LateLine (n d available : ℕ) where
  p : Labels n → Ticket → Path
  H : Labels n → Ticket → Prop
  pool : Finset (Labels n)
  law : ∀ j ∈ pool,LateLaw (p j) (H j)
  size : pool.card=available
  plan : LatePlan (Labels n) d

variable (u : Joint.Query) (a d : ℕ)
structure Split (n : ℕ) (u : Joint.Query) (a d : ℕ) where
  count : ℕ
  lines : Fin count → LateLine n d (u.total-a)

variable (S : Split n u a d)
def withLate (x : Labels n → Ticket) :=
  ∑ j,lateSum (S.lines j).p (S.lines j).H (S.lines j).pool d (S.lines j).plan x
def beforeLate (x : Labels n → Ticket) :=
  ∑ j,poolMask (S.lines j).H x

theorem splitBound :
    ∑ x,withLate u a d S x ≤ dated u a d * ∑ x,beforeLate u a d S x := by
  unfold withLate beforeLate
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun x j => poolMask (S.lines j).H x),mul_sum]
  exact sum_le_sum fun j _ => lateBound _ _ _ d _ (S.lines j).law u a (S.lines j).size

def onSection (D : Finset (Bucket n)) (F : Bucket n → Ticket → ℚ) (x : Labels n → Ticket) :=
  if (pairDraw n x).1 ∈ D then F (pairDraw n x).1 (pairDraw n x).2 else 0

theorem onSectionSum (D : Finset (Bucket n)) (F : Bucket n → Ticket → ℚ) :
    (∑ x,onSection D F x)/Fintype.card Ticket = ∑ b ∈ D,avg (F b) := by
  have eq := Equiv.sum_comp (pairDraw n) (fun q => if q.1 ∈ D then F q.1 q.2 else 0)
  unfold onSection avg
  rw [eq,Fintype.sum_prod_type,←sum_div]
  apply congrArg (fun q : ℚ => q/(Fintype.card Ticket:ℚ))
  rw [←sum_subset (subset_univ D) (f:=fun b => ∑ z,if b ∈ D then F b z else 0)
    (by intro b _ h;simp only [if_neg h,sum_const_zero])]
  exact sum_congr rfl fun b h => sum_congr rfl fun z _ => if_pos h

theorem splitSection (D : Finset (Bucket n)) (F G : Bucket n → Ticket → ℚ)
    (w : ℚ) (pos : 0≤w)
    (after : ∀ x,onSection D F x ≤ w * withLate u a d S x)
    (before : ∀ x,beforeLate u a d S x ≤ onSection D G x) :
    (∑ b ∈ D,avg (F b)) ≤ (dated u a d*w)*∑ b ∈ D,avg (G b) := by
  rw [←onSectionSum,←onSectionSum,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have r := sum_le_sum (s:=univ) (fun x _ => after x)
  have q := sum_le_sum (s:=univ) (fun x _ => before x)
  rw [←mul_sum] at r
  rw [mul_comm (dated u a d),mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_left
    ((splitBound u a d S).trans (mul_le_mul_of_nonneg_left q (datedNN u a d))) pos)
#print axioms splitSection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last

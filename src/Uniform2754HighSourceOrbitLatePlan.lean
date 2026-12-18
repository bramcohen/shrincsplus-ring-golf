import Uniform2754HighSourceOrbitLateLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false

variable {I : Type} [Fintype I] [DecidableEq I] (p : I → Ticket → Path) (H : I → Ticket → Prop)
abbrev LateSlot := {v : Slot // 19≤v.t ∧ v.t≤44}
def chargeLate (T : Finset I) (v : I → LateSlot) (i : I) (x : Ticket) :=
    if i∈T then Masks.ind (H i x ∧ (p i x).site (v i).val.t=(v i).val.u)
    else Masks.ind (H i x)

def poolMask (b : I → Ticket) := ∏ i,Masks.ind (H i (b i))

theorem fixedLate (T : Finset I) (v : I → LateSlot) (ok : ∀ i ∈ T,LateLaw (p i) (H i)) :
    (∑ b : I → Ticket,∏ i,chargeLate p H T v i (b i)) ≤
    (1/2048:ℚ)^T.card * ∑ b,poolMask H b := by
  unfold poolMask
  rw [←Fintype.prod_sum (chargeLate p H T v),←Fintype.prod_sum (fun i x => Masks.ind (H i x))]
  let r := fun i => if i∈T then (1/2048:ℚ) else 1
  have rate : ∏ i,r i=(1/2048:ℚ)^T.card := by
    unfold r
    rw [←prod_filter]
    simp
  rw [←rate,←prod_mul_distrib]
  apply prod_le_prod
  · intro i _
    apply sum_nonneg
    intro x _
    unfold chargeLate
    split <;> exact indPos _
  intro i _
  by_cases m : i∈T
  · simp only [r,chargeLate,if_pos m]
    exact ok i m (v i).val (v i).property.1 (v i).property.2
  simp [r,m,chargeLate]

abbrev LatePlan (I : Type) (d : ℕ) := Finset I → Fin d.factorial → I → LateSlot
def lateSum (pool : Finset I) (d : ℕ) (v : LatePlan I d) (b : I → Ticket) :=
  ∑ T ∈ pool.powersetCard d,∑ l : Fin d.factorial,∏ i,chargeLate p H T (v T l) i (b i)

theorem lateBound (pool : Finset I) (d : ℕ) (v : LatePlan I d)
    (ok : ∀ i ∈ pool,LateLaw (p i) (H i)) (u : Joint.Query) (a : ℕ)
    (size : pool.card=u.total-a) :
    (∑ b,lateSum p H pool d v b) ≤ dated u a d * ∑ b,poolMask H b := by
  unfold lateSum
  rw [sum_comm]
  refine le_trans (b:=∑ _ ∈ pool.powersetCard d,∑ _ : Fin d.factorial,
    (1/2048:ℚ)^d * ∑ b,poolMask H b) ?_ ?_
  · apply sum_le_sum
    intro T h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    rw [sum_comm]
    apply sum_le_sum
    intro l _
    have e := fixedLate p H T (v T l) (fun i m => ok i (sub m))
    rwa [sz] at e
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_powersetCard,card_univ,
    Fintype.card_fin,size,dated,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,div_pow,
    one_pow]
  exact le_of_eq (by ring)
#print axioms lateBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last

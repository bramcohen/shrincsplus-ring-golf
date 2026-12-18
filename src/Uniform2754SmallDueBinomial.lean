import Uniform2754ChainCompactWindowMultiplicity
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Duty
open Finset Repair.Length.Minimal
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
variable {I V : Type} [DecidableEq I] [AddCommMonoid V]

abbrev Band (V : Type) := ℕ × ℚ × V

def binSum : List (Band V) → (V → ℚ) → ℚ
  | [],F => F 0
  | (n,p,v)::bs,F => ∑ k ∈ range (n+1), (n.choose k:ℚ) *
      (p^k * binSum bs (fun x => F (k • v + x)))

inductive Split (w : I → ℚ) (z : I → V) : Finset I → List (Band V) → Prop where
  | empty : Split w z ∅ []
  | more {A B : Finset I} {p : ℚ} {v : V} {bs : List (Band V)}
      (dis : Disjoint A B) (eq : ∀ i∈A, w i=p ∧ z i=v) (tail : Split w z B bs) :
      Split w z (A ∪ B) ((A.card,p,v)::bs)

theorem collapse {w : I → ℚ} {z : I → V} {S : Finset I} {bs : List (Band V)}
    (h : Split w z S bs) (F : V → ℚ) :
    (∑ U ∈ S.powerset,(∏ i ∈ U,w i) * F (∑ i ∈ U,z i)) = binSum bs F := by
  induction h generalizing F with
  | empty => simp [binSum]
  | @more A B p v bs dis eq tail ih =>
    rw [combine A B dis,binSum,←bySize A (fun k => p^k * binSum bs (fun x => F (k • v + x)))]
    refine sum_congr rfl fun a ha => ?_
    rw [←ih,mul_sum]
    refine sum_congr rfl fun b hb => ?_
    have sub := mem_powerset.mp ha
    have d := dis.mono sub (mem_powerset.mp hb)
    have pw : (∏ i ∈ a,w i) = p^a.card :=
      (prod_congr rfl (g:=fun _ => p) (fun i hi => (eq i (sub hi)).1)).trans (prod_const _)
    have sv : (∑ i ∈ a,z i) = a.card • v :=
      (sum_congr rfl (g:=fun _ => v) (fun i hi => (eq i (sub hi)).2)).trans (sum_const _)
    rw [prod_union d,sum_union d,pw,sv,mul_assoc]
#print axioms collapse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Duty

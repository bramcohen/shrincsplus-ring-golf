import Uniform2754TransportTable
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 550

/-- Owner roots project the first component down to 120 bits. Keep the
extra bit only in the counting partition, never in the control. -/
def truncate (v : Label) : Label :=
  (⟨v.1.val % 2^120,by omega⟩,v.2)

theorem truncate_label (a : Answer) :
    (truncate (label a)).1.val = a.val % 2^120 := by
  simp only [truncate,label]
  omega

variable {I D S : Type}
def output (hidden : Read I → Bool) (r : Read I) (v : Label) : Option Label :=
  if hidden r then none else
  match r with
  | .owner .. => some (truncate v)
  | _ => some v

def evalTag (x : D → Label) : Label ⊕ D → Label
  | .inl v => v
  | .inr i => x i

namespace Prefix
variable (t : Prefix D I S)
def charge (x : D → Label) (a : Cell → Answer) (hidden : Read I → Bool) : ℚ :=
  (((fetch t.ctrl (t.cell x) (output hidden)).histories a t.fuel (t.start,[])).card : ℚ) /
    Fintype.card (Cell → Answer)

theorem first_product (x : D → Label) (a : Cell → Answer)
    (hidden : Read I → Bool) (tag : Read I → Label ⊕ D)
    (matchAt : ∀ i ∈ (t.trace x).2, label (a (t.cell x i)) = evalTag x (tag i))
    (visibleAt : ∀ i ∈ (t.trace x).2, t.visible x i = output hidden i (evalTag x (tag i))) :
    t.charge x a hidden = (((t.trace x).2.map tag).map (mass ∘ evalTag x)).prod := by
  have nd : ((t.trace x).2.map (t.cell x)).Nodup := by
    have same : Same (t.keys x) (t.cell x) :=
      fun i j => ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    unfold trace
    rw [run_eq same t.ctrl (v:=t.visible x) (fun _ => rfl)]
    exact once _ _ _ _ _ _ (by simp)
  unfold charge
  rw [t.used_table x a (output hidden) (by
    intro i hi
    rw [matchAt i hi]
    exact visibleAt i hi)]
  unfold keysOf
  rw [List.prod_toFinset _ nd,List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply,matchAt i hi]

variable [Fintype D] [DecidableEq D]
theorem factor (x : D → Label) (a : Cell → Answer)
    (hidden : Read I → Bool) (tag : Read I → Label ⊕ D) (fixed : List Label)
    (matchAt : ∀ i ∈ (t.trace x).2, label (a (t.cell x i)) = evalTag x (tag i))
    (visibleAt : ∀ i ∈ (t.trace x).2, t.visible x i = output hidden i (evalTag x (tag i)))
    (layout : ((t.trace x).2.map tag).Perm
      (fixed.map Sum.inl ++ (univ : Finset D).toList.map Sum.inr)) :
    t.charge x a hidden = prior x * (fixed.map mass).prod := by
  rw [first_product t x a hidden tag matchAt visibleAt,
    (layout.map (mass ∘ evalTag x)).prod_eq,List.map_append,List.prod_append,List.map_map,
    List.map_map,mul_comm]
  change ((univ : Finset D).toList.map (fun i => mass (x i))).prod * (fixed.map mass).prod = _
  unfold prior
  rw [← List.prod_toFinset (fun i => mass (x i)) (Finset.nodup_toList univ),Finset.toList_toFinset]

#print axioms factor
end Prefix
end
end Uniform2754.Menu.Transport

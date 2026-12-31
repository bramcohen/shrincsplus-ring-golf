import VerificationFoldSchedule
namespace Alias29.U2752.VerifyChains.Fold
open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Row)
set_option autoImplicit false
def left (r : Row) (p : Nat) :=
 if p < r.pairs then 2*p else r.plain + 2*(p-r.pairs)
structure Prior (r : Row) (i : Fin 9) (p : Nat) : Prop where
 available : p < r.pairs + Row.delay i
 ten : p < 10
 earlier : 2 * Row.delay i ≤ i.val
 first : left r p < r.plain + 2 * Row.delay i
 second : ¬ (p < r.pairs ∧ r.plain ≤ 2*p+1) → left r p + 1 < r.plain + 2 * Row.delay i
 pad : (p < r.pairs ∧ r.plain ≤ 2*p+1) ↔ r.plain = 13 ∧ p = 6
theorem available (l : Fin 4) (i : Fin 9) (j : Nat) :
  let r := layer l.val
  r.schedule i j < r.pairs + Row.delay i := by
 obtain ⟨_,hm,_⟩ := shape l
 dsimp only [Row.schedule]
 split
 · split
   · omega
   · have ht : 2 ≤ Row.delay i := by unfold Row.delay at *; split_ifs at * <;> omega
     omega
 · exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_add_right _ _)
theorem prior (l : Fin 4) (i : Fin 9) (j : Nat) :
  let r := layer l.val
  Prior r i (r.schedule i j) := by
 obtain ⟨hn,hm,_⟩ := shape l
 have md : Row.delay i ≤ 3 := by unfold Row.delay; split_ifs <;> decide
 have first : 2 * Row.delay i ≤ i.val := by unfold Row.delay; split_ifs <;> omega
 have m : (layer l.val).pairs = ((layer l.val).plain + 1) / 2 := rfl
 have hp := available l i j
 refine ⟨hp,by omega,first,?_,?_,by omega⟩
 · unfold left
   split <;> omega
 · intro real
   unfold left
   split <;> omega
variable {r : Row} {i : Fin 9} {p : Nat}
#print axioms available
#print axioms prior
end Alias29.U2752.VerifyChains.Fold

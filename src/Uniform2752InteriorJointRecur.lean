import Uniform2752InteriorRoundedRows

/-! The rounded recurrence needs only the success check. See JointRecur2752. -/
namespace Uniform2752InteriorBandTargets
open Uniform2752InteriorBandValue
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Rounding

def StateLe (x : QFlags × QChanges) (y : Flags × Changes) := F x.1 y.1 ∧ Z x.2 y.2

theorem blockLe {x y} (h : StateLe x y) (den front : Nat) (B : BlockIn) :
    StateLe (qblockStep den front x B) (blockStep den front y B) := by
  unfold qblockStep blockStep
  refine (same B.flags).folds (P := StateLe) ⟨.nil,.nil⟩ ?_
  intro a b fi fj start eq
  subst fj
  obtain ⟨v,extra⟩ := flagLe h.1 h.2 den front B.first fi
  constructor
  · exact start.1.join (.cons ⟨rfl,v⟩ .nil)
  · refine extra.folds (P := Z) start.2 ?_
    intro l m i j e ij
    try dsimp only
    rw [ij.1]
    exact changeLe e _ _ ij.2

theorem vecLe (v : Vec) : V (qvec v) v := by
  induction v with
  | nil => exact .nil
  | cons x _ ih => exact .cons ⟨le_rfl,le_rfl⟩ ih

theorem finalLe (den front : Nat) (T0 T4 : Vec) (blocks : List BlockIn) :
    StateLe (blocks.foldl (qblockStep den front) ([(0,qvec T0),(4,qvec T4)],[]))
      (blocks.foldl (blockStep den front) ([(0,T0),(4,T4)],[])) := by
  refine (same blocks).folds (P := StateLe) ?_ ?_
  · exact ⟨.cons ⟨rfl,vecLe T0⟩ (.cons ⟨rfl,vecLe T4⟩ .nil),.nil⟩
  · intro x y B C h e
    subst C
    exact blockLe h _ _ B

theorem dotLe {x y} (h : F x y) (initial : List Nat) :
    (initial.zip ((qlookup x 0).getD [])).foldl (fun s p => s + (p.1 : ℚ) * p.2.2) 0 ≤
    (((initial.zip ((lookup y 0).getD [])).foldl (fun s p => s + p.1 * p.2.2) 0 : Nat) : ℚ) := by
  have v := lookupLe h 0 (a := []) (b := []) .nil
  refine (v.zipped initial).folds (P := fun (a : ℚ) (b : Nat) => a ≤ (b : ℚ)) (by simp) ?_
  intro a b i j e ij
  try dsimp only
  rw [ij.1, Nat.cast_add, Nat.cast_mul]
  exact add_le_add e (mul_le_mul_of_nonneg_left ij.2.2 (Nat.cast_nonneg _))


#print axioms blockLe
#print axioms vecLe
#print axioms finalLe
#print axioms dotLe
end Rounding

theorem recurTarget_of_some (den front : Nat) (T0 T4 : Vec)
    (blocks : List BlockIn) (initial : List Nat) {x : Nat}
    (ev : value den front T0 T4 blocks initial = some x) :
    RecurTarget den front T0 T4 blocks initial := by
  refine ⟨x,ev,?_⟩
  unfold value at ev
  try dsimp only at ev
  split at ev
  · have e := Option.some.inj ev
    rw [← e]
    exact Rounding.dotLe (Rounding.finalLe den front T0 T4 blocks).1 initial
  · contradiction

theorem recurTarget_iff (den front : Nat) (T0 T4 : Vec)
    (blocks : List BlockIn) (initial : List Nat) :
    RecurTarget den front T0 T4 blocks initial ↔
      (value den front T0 T4 blocks initial).isSome = true := by
  constructor
  · rintro ⟨x,ev,_⟩
    rw [ev]
    rfl
  · intro ok
    cases ev : value den front T0 T4 blocks initial with
    | none => simp [ev] at ok
    | some x => exact recurTarget_of_some den front T0 T4 blocks initial ev

#print axioms recurTarget_of_some
#print axioms recurTarget_iff
end
end Uniform2752InteriorBandTargets

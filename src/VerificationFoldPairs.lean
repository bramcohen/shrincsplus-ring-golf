import VerificationFoldSchedule

/-! §3.4. Pair order from the three-tier fold (S54F/Fold.lean at
7f158394, linked in Uniform2753CountScreen). Preserve the gap for the
right padding word separately from the list of actual endpoints.
The six absorbing endpoints paired in the upper tiers start at
`plain`, including when `plain` is odd. -/

namespace Alias29.U2752.VerifyChains.Fold
open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Row)
set_option autoImplicit false

abbrev Node := BitVec 129
abbrev Pair := Node × Node

def left (r : Row) (p : Nat) :=
  if p < r.pairs then 2*p else r.plain + 2*(p-r.pairs)

def table (r : Row) (ends : Nat → Node) (p : Nat) : Pair :=
  (ends (left r p), if p < r.pairs ∧ r.plain ≤ 2*p+1 then 0 else ends (left r p+1))

/-- The entire preceding tier suffices. In particular the two middle
chains never read each other, and neither do the last three. -/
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

/-- Changing any later endpoint, including a previous chain in the same
tier, leaves the selected pair unchanged. -/
theorem Prior.agree (h : Prior r i p) {a b : Nat → Node}
    (same : ∀ k < r.plain + 2 * Row.delay i, a k = b k) :
    table r a p = table r b p := by
  unfold table
  rw [same _ h.first]
  split
  · rfl
  · next real => rw [same _ (h.second real)]

def fromList (r : Row) (xs : List Node) := table r fun k => xs.getD k 0

/-- The verifier can read from its growing vector of completed
endpoints. Extending this vector to the full layer gives the same pair. -/
theorem Prior.append (h : Prior r i p) (xs ys : List Node)
    (ready : r.plain + 2 * Row.delay i ≤ xs.length) :
    fromList r (xs ++ ys) p = fromList r xs p := by
  apply h.agree
  intro k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hk.trans_le ready)]
  rfl

/-- Both payload words come from the actual prefix, except for the
unique padded right endpoint on HT1 and HT3. -/
theorem Prior.read (h : Prior r i p) (xs : List Node)
    (ready : r.plain + 2 * Row.delay i ≤ xs.length) :
    fromList r xs p =
      (xs[left r p]'(h.first.trans_le ready),
       if pad : r.plain = 13 ∧ p = 6 then 0
       else xs[left r p + 1]'((h.second (mt h.pad.mp pad)).trans_le ready)) := by
  unfold fromList table
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h.first.trans_le ready),
    Option.getD_some, h.pad]
  split
  · rfl
  · next no =>
    rw [List.getElem?_eq_getElem ((h.second (mt h.pad.mp no)).trans_le ready)]
    rfl

#print axioms available
#print axioms prior
#print axioms Prior.agree
#print axioms Prior.append
#print axioms Prior.read
end Alias29.U2752.VerifyChains.Fold

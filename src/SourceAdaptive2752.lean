import RetainBundle2752

/-! SourceLean2752.md, Branch on the first two distinct indices. -/
namespace RetainBatch2752
set_option autoImplicit false
variable {α : Type}

def witnessBit (index : α → Nat) (a : Nat) : Batch α → Option Nat
  | [] => none
  | x::xs => if a = index x.1 then witnessBit index a xs
    else some ((a ^^^ index x.1).log2)

def adaptive [DecidableEq α] (index : α → Nat) : Nat → Batch α → Batch α
  | 0, xs => xs.foldr push []
  | _+1, [] => []
  | n+1, x::xs =>
    match witnessBit index (index x.1) xs with
    | none => (x::xs).foldr push []
    | some k =>
      let sides := partition index k (x::xs)
      adaptive index n sides.1 ++ adaptive index n sides.2

theorem adaptive_eq [DecidableEq α] (F : α → Nat) (index : α → Nat) (fuel : Nat)
    (xs : Batch α) : value F (adaptive index fuel xs) = value F xs := by
  have leaf (ys : Batch α) : value F (ys.foldr push []) = value F ys :=
    radix_eq F index 0 ys
  induction fuel generalizing xs with
  | zero => exact leaf xs
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [adaptive]
      split
      · exact leaf _
      · simp only [append_eq, ih, partition_eq]

#print axioms adaptive_eq
end RetainBatch2752

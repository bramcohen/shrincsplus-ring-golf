import RetainColumnBands2752

namespace RetainPacked2752
open RetainBatch2752
set_option autoImplicit false

/-- Compact key for load six. Collisions at larger loads only reduce sharing. -/
def smallKey (x : Column) :=
  let a := x.1
  let counts := ((a.k*8+a.x)*8+a.rem)*8+a.n
  (((counts*4+a.tx)*4+a.tag)*4+a.inc.toNat*2+a.seen.toNat)*8+x.2

def condense := radix smallKey 21

def Encodes (u b q : Nat) (xs : Batch Output) (ys : Batch Column) : Prop :=
  (∀ F, value F (expand (regularGood u b q) xs) = value F ys) ∧
    expand (regularRest u b q) xs = []

theorem Encodes.check (u b q : Nat) (xs : Batch Output) (ys : Batch Column)
    (good : condense (expand (regularGood u b q) xs) = ys)
    (rest : expand (regularRest u b q) xs = []) : Encodes u b q xs ys := by
  refine ⟨fun F => ?_, rest⟩
  rw [← good, condense, radix_eq]

theorem Encodes.append {u b q : Nat} {xs zs : Batch Output} {ys ws : Batch Column}
    (a : Encodes u b q xs ys) (c : Encodes u b q zs ws) :
    Encodes u b q (xs ++ zs) (ys ++ ws) := by
  constructor
  · intro F
    rw [expand, List.flatMap_append, append_eq, append_eq]
    change value F (expand (regularGood u b q) xs) + value F (expand (regularGood u b q) zs) = _
    rw [a.1, c.1]
  · rw [expand, List.flatMap_append]
    change expand (regularRest u b q) xs ++ expand (regularRest u b q) zs = []
    rw [a.2, c.2]
    rfl

end RetainPacked2752

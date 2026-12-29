import RetainColumnBands2752

namespace RetainPacked2752
open RetainBatch2752

theorem sevenBands (band : Nat → Nat → Batch Output)
    (F : Output → Nat)
    (split : ∀ lo mid hi : Nat, lo ≤ mid → mid ≤ hi →
      value F (band lo hi) = value F (band lo mid) + value F (band (mid+1) hi)) :
    value F (band 0 6) =
      value F (band 0 0 ++ band 1 1 ++ band 2 2 ++ band 3 3 ++
        band 4 4 ++ band 5 5 ++ band 6 6) := by
  rw [split 0 5 6 (by decide) (by decide), split 0 4 5 (by decide) (by decide),
    split 0 3 4 (by decide) (by decide), split 0 2 3 (by decide) (by decide),
    split 0 1 2 (by decide) (by decide), split 0 0 1 (by decide) (by decide)]
  simp only [append_eq, Nat.add_assoc]
  <;> rfl

end RetainPacked2752

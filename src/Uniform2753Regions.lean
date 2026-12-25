import Uniform2753Storage
namespace Uniform2753.Bridge.Tree.Levels.Storage
def placed (s : Schedule) (r shift : ℕ) : Prop :=
  let scratch := 0x58c000 - shift
  let buckets := 0x5b8000 - shift
  0x190000 + (bytes r 0 s).1 ≤ scratch ∧
  scratch + 8 * 22528 = buckets ∧
  buckets + (bytes r 0 s).2 ≤ 0xdd3000 ∧
  scratch % 4096 = 0 ∧ buckets % 4096 = 0

theorem place {s : Schedule} {r shift a b : ℕ} (h : room s r shift a b)
    (alignment : shift % 4096 = 0) : placed s r shift := by
  unfold room at h
  unfold placed
  dsimp only at h ⊢
  omega

theorem allPlaced : placed h0 8 0 ∧ placed h1 3 0 ∧ placed h2 8 0 ∧ placed h3 5 16384 :=
  ⟨place margins.1 rfl,place margins.2.1 rfl,place margins.2.2.1 rfl,place margins.2.2.2 rfl⟩

#print axioms allPlaced
end Uniform2753.Bridge.Tree.Levels.Storage

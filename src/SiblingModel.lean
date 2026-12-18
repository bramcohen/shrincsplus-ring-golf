import SiblingLift
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
open Block
attribute [local instance] records population
attribute [local irreducible] edge lastBit roll token priceOne echo

variable {q : ℕ} (x : Phys) (seven : Bool) (t : Fin 14)
structure Models (I M : Finset (Fin q)) (α : Alphabet q) : Prop where
  recovers : ∀ j v u, compatible x t I M j v → compatible x t I M j u → ∀ w y,
    α.code j v w=α.code j u y →
      cutScript t (script x v)=cutScript t (script x u) ∧ w=y
  grants : ∀ j v, compatible x t I M j v → ∀ w,
    α.G j (α.code j v w) = send x v (slotAt t) w
  outputs : ∀ j v, compatible x t I M j v → ∀ w,
    α.F j (α.code j v w) ↔ leaves x v t
  price : ∀ (B : Fin q → Path) j, compatible x t I M j (B j) → ∀ w,
    chunkPrice x (B j) seven t/255 ≤ factorAt x B seven t M j * α.P j (α.code j (B j) w)

def realized (q : ℕ) (w : Kernel) := ∀ u : Fin 14, ∀ I M : Finset (Fin q), Disjoint I M →
  (u.val < 2 → M=∅) → ∃ α, Models x seven u I M α ∧ alphabetFits u w I M α

variable (i : Fin 31) (a b : Item i x)

theorem asCover (S : Finset (Item i x)) (M : Finset (Fin (load i))) (α : Alphabet (load i))
    (hs : ∀ c ∈ S, commonBefore i x a c t)
    (hr : ∀ c ∈ S, R x (paths i x c) t=M)
    (m : Models x seven t (K x (paths i x a) t) M α) :
    LocalCover i x seven t α.G α.P α.F S α.code (factorAt x (paths i x a) seven t M) := by
  have f (c : Item i x) (u : c ∈ S) := applies _ _ _ _ _ (hs c u) M (hr c u)
  refine ⟨α.nn,factorNN _ _ _ _ _,fun j c u d v => m.recovers _ _ _ (f c u j) (f d v j),
    fun j c u => m.grants _ _ (f c u j),fun j c u => m.outputs _ _ (f c u j),?_⟩
  intro j c u w
  rw [(fixedBins _ _ _ _ _ _ (hs c u)).2 M]
  exact m.price _ _ (f c u j) w


#print axioms asCover
end
end Short2755.Primary.Trio.Track.Sibling

import LabelLift
import PrefixLabels
import TriggerCost
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population

structure Alphabet (q : ℕ) where
  A : Fin q → Type
  finite : ∀ j, Fintype (A j)
  G : ∀ j, A j → Vec
  P : ∀ j, A j → ℚ
  F : ∀ j, A j → Prop
  code : ∀ j, Path → Word → A j
  nn : ∀ j a, 0 ≤ P j a

attribute [local instance] Alphabet.finite
variable {q : ℕ} (x : Phys) (seven : Bool) (t : Fin 14)
def compatible (I M : Finset (Fin q)) (j : Fin q) (v : Path) :=
  (active x v t ↔ j∈I) ∧ (triggered x v t ↔ j∈M)

structure Models (I M : Finset (Fin q)) (α : Alphabet q) : Prop where
  recovers : ∀ j v u, compatible x t I M j v → compatible x t I M j u → ∀ w y,
    α.code j v w=α.code j u y →
      cutScript t (script x v)=cutScript t (script x u) ∧ w=y
  grants : ∀ j v, compatible x t I M j v → ∀ w,
    α.G j (α.code j v w) = grant x v (slotAt t) w
  outputs : ∀ j v, compatible x t I M j v → ∀ w,
    α.F j (α.code j v w) ↔ active x v (t.val+1)
  price : ∀ (B : Fin q → Path) j, compatible x t I M j (B j) → ∀ w,
    chunkPrice x (B j) seven t/255 ≤ factorAt x B seven t M j * α.P j (α.code j (B j) w)

def alphabetFits (w : Kernel) (I M : Finset (Fin q)) (α : Alphabet q) :=
  ∀ k (d : Fin 54), rankKernel t d α.G α.P α.F k ≤ w.edge t I.card M.card k d

def realized (q : ℕ) (w : Kernel) := ∀ u : Fin 14, ∀ I M : Finset (Fin q), Disjoint I M →
  (u.val < 2 → M=∅) → ∃ α, Models x seven u I M α ∧ alphabetFits u w I M α

variable (i : Fin 31) (a b : Item i x)

theorem fixedBins (h : commonBefore i x a b t) :
    eligible x (paths i x a) t = eligible x (paths i x b) t ∧
    ∀ M, factorAt x (paths i x a) seven t M = factorAt x (paths i x b) seven t M := by
  have z : oldBin x (paths i x a) t = oldBin x (paths i x b) t := by
    rw [oldBin,oldBin,commonZ _ _ _ _ _ h _ le_rfl t.isLt,commonV _ _ _ _ _ h _ le_rfl t.isLt]
  have y : youngBin x (paths i x a) t = youngBin x (paths i x b) t := by
    rw [youngBin,youngBin,commonY _ _ _ _ _ h _ le_rfl t.isLt]
  constructor
  · rw [eligible,eligible,baseBin,baseBin,z,y,commonK _ _ _ _ _ h _ le_rfl t.isLt,
      commonX _ _ _ _ _ h _ le_rfl t.isLt,commonY _ _ _ _ _ h _ le_rfl t.isLt]
  · intro M
    funext j
    unfold factorAt unitRate
    rw [z,y]

theorem applies (h : commonBefore i x a b t) (M : Finset (Fin (load i)))
    (e : R x (paths i x b) t=M) (j : Fin (load i)) :
    compatible x t (K x (paths i x a) t) M j (paths i x b j) := by
  rw [commonK _ _ _ _ _ h _ le_rfl t.isLt,←e]
  simp only [compatible,K,R,U,mem_filter,mem_univ,true_and,mem_sdiff,triggered]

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
end Short2755.Primary.Trio.Track.Block

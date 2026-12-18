import AtomMass
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population

variable (q : ℕ) (seven : Bool) (w : Kernel)
def upperRows :=
  ∀ x, ordinaryTarget x seven → ∀ t : Fin 14, ∀ I M : Finset (Fin q),
    Disjoint I M → (t.val<2 → M=∅) → ∃ β : Alphabet q,
      (∀ j z, atomMass (finiteAlphabet x seven t I M) j z ≤ atomMass β j z) ∧
      alphabetFits t w I M β

theorem atomReady (h : upperRows q seven w) (x : Phys) (hx : ordinaryTarget x seven) :
    realized x seven q w := by
  intro t I M disj early
  obtain ⟨β,cover,pay⟩ := h x hx t I M disj early
  refine ⟨finiteAlphabet x seven t I M,physicalModel x seven t I M early,?_⟩
  intro n d
  exact (atomBound _ t d n β cover).trans (pay n d)

theorem roofBound {A : Type} [Fintype A] (f : A → ℚ) (c : ℚ) (c0 : 0 ≤ c)
    (h : ∀ y, f y ≤ c) : roof f ≤ c := by
  apply Finset.sup'_le
  intro u hu
  rcases mem_insert.mp hu with rfl|p
  · exact c0
  obtain ⟨a,_,rfl⟩ := mem_image.mp p
  exact h a

theorem kernelBound (h : upperRows q seven w) (t : Fin 14) (k r n : ℕ) (d : Fin 54) :
    (finiteKernel q seven).edge t k r n d ≤ w.edge t k r n d := by
  change finiteEdge q seven t k r n d ≤ _
  rw [finiteEdge,atFin]
  apply roofBound _ _ (w.pos _ _ _ _ _)
  rintro ⟨x,I,M⟩
  rw [rankAt]
  split
  · rename_i a
    obtain ⟨hx,m,e,rfl,rfl⟩ := a
    obtain ⟨β,cover,pay⟩ := h x hx t I M m e
    exact (atomBound _ t d n β cover).trans (pay n d)
  · exact w.pos _ _ _ _ _

#print axioms atomReady
#print axioms kernelBound
end
end Short2755.Primary.Trio.Track.Block

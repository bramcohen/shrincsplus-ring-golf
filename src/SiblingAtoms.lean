import AtomRoles
import SiblingKernel
import SiblingStages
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
set_option maxRecDepth 12000
attribute [local irreducible] roof chunkPrice readLetter
variable {q : ℕ} (x : Phys) (seven : Bool) (t : Fin 14) (I M : Finset (Fin q)) (j : Fin q)

theorem roleEq (U V : Finset (Fin 1)) (a : j∈I ↔ 0∈U) (b : j∈M ↔ 0∈V) (z : Atom) :
    atomMass (finiteAlphabet x seven t I M) j z =
      atomMass (finiteAlphabet x seven t U V) 0 z := by
  have p : priceLetter x seven t I M j = priceLetter x seven t U V 0 := by
    funext l
    unfold priceLetter
    apply congrArg roof
    funext v
    have h : compatible x t I M j v.1 ↔ compatible x t U V 0 v.1 :=
      and_congr (iff_congr Iff.rfl a) (iff_congr Iff.rfl b)
    rw [rawLetter,rawLetter]
    split
    · rename_i s
      rw [if_pos (show readLetter x t v=l.val ∧ compatible x t U V 0 v.1 from ⟨s.1,h.mp s.2⟩)]
      by_cases e : j∈M
      · rw [if_pos e,if_pos (b.mp e)]
      · rw [if_neg e,if_neg (mt b.mpr e)]
    · rename_i s
      rw [if_neg (show ¬(readLetter x t v = l.val ∧ compatible x t U V 0 v.1) from
        fun d => s ⟨d.1,h.mpr d.2⟩)]
  dsimp only [atomMass,atom,finiteAlphabet]
  rw [p]
  apply sum_congr
  · apply univEq
  · intro y _; rfl

def oneMass (r : Role) :=
  atomMass (finiteAlphabet x seven t (q:=1) (if r=.present then univ else ∅)
    (if r=.start then univ else ∅)) 0

theorem threeRoles (d : Disjoint I M) (z : Atom) :
    atomMass (finiteAlphabet x seven t I M) j z = oneMass x seven t (role I M j) z := by
  unfold oneMass
  apply roleEq
  · by_cases a : j∈I <;> simp [role,a]
    split <;> simp
  · by_cases a : j∈I
    · simp [role,a,disjoint_left.mp d a]
    by_cases b : j∈M <;> simp [role,a,b]

theorem roleBound (w : Kernel)
    (covers : ∀ y, ordinaryTarget y seven → ∀ u : Fin 14, ∀ K R : Finset (Fin q),
      Disjoint K R → (u.val<2 → R=∅) → ∃ β : Alphabet q,
        (∀ k z, oneMass y seven u (role K R k) z ≤ atomMass β k z) ∧ alphabetFits u w K R β) :
    upperRows q seven w := by
  intro y hy u K R d e
  obtain ⟨β,h,b⟩ := covers _ hy u K R d e
  exact ⟨β,fun k z => (threeRoles y seven u K R k d z).le.trans (h k z),b⟩

#print axioms roleBound
end
end Short2755.Primary.Trio.Track.Sibling

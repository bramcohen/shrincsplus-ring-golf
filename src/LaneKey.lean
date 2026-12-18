import PrefixProduct
import BlockFactor
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population

def cutScript (t : ℕ) (s : Script) : Script :=
  ⟨false,fun n => if stage n.val=t then s.word n else .none,
   if t=13 then s.endBit else none,if t=13 then s.projection else none⟩

theorem cutUnique {s r : Script} (start : s.startSame=r.startSame)
    (cuts : ∀ t<14, cutScript t s = cutScript t r) : s=r := by
  have e : s.endBit = r.endBit := by simpa [cutScript] using congrArg Script.endBit (cuts 13 (by decide))
  have p : s.projection = r.projection := by simpa [cutScript] using congrArg Script.projection (cuts 13 (by decide))
  have w : s.word=r.word := by
    funext n
    have h := congrArg (fun z : Script => z.word n) (cuts (stage n) (containsStage n (by omega)).1)
    simpa only [cutScript,if_true] using h
  cases s;cases r;congr

variable (i : Fin 31) (x : Phys) (l : Lane)
def blockKey (t : ℕ) (a : Item i x) := fun j => cutScript t (script x (paths i x a j))
def masked (S : Finset (Fin (load i))) :=
  (fibre i x l).filter fun a => pathStart x i a = S

theorem cardStart (a : Item i x) (ha : a ∈ fibre i x l) :
    (pathStart x i a).card = entry l := by
  rw [←(mem_filter.mp ha).2,entry,route,firstCount]
  rfl

theorem readStart (a : Item i x) (j : Fin (load i)) :
    (script x (paths i x a j)).startSame=true ↔ j∈pathStart x i a := by
  unfold pathStart originSet
  rw [Finset.mem_filter]
  simp [script,starts]

theorem keyUnique (S : Finset (Fin (load i))) (A : Finset (Item i x))
    (sub : A ⊆ masked i x l S) (eq : agreed (blockKey i x) A 14) : A.card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  apply (labels i x).symm.injective
  apply faithful i x
  funext j
  change script x (paths i x a j) = script x (paths i x b j)
  apply cutUnique
  · apply Bool.eq_iff_iff.mpr
    rw [readStart,readStart,(mem_filter.mp (sub ha)).2,(mem_filter.mp (sub hb)).2]
  · exact fun t ht => congrFun (eq a ha b hb t ht) j

#print axioms keyUnique
end
end Short2755.Primary.Trio.Track.Block

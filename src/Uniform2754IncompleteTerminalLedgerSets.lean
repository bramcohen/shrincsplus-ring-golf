import Uniform2754IncompleteTerminalChargeSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {M N : ℕ} {x y : Fin n → Choice} {m l : MaskRow s} {e : Shape n}

theorem ledgerSets36 (L : Lists 36 k r b s) (ok : needed 36 k r b s)
    (a : WordWitness 36 k r b s 36 m x M) (d : WordWitness 36 k r b s 40 l y N)
    (f : (from36 L x y M N e).freshSet 36 s = newcomer k r b s) :
    let c := from36 L x y M N e
    c.Partition 36 s ∧ c.repairMatch 36 e ∧ c.ordinaryLabels 36 = active s x ∪ added s y false := by
  intro c
  have o : c.ordinaryLabels 36 = active s x ∪ added s y false := by
    change added s x true ∪ added s y false = _
    rw [paidAdded]
  obtain ⟨key,dis⟩ := L.wordSplit le_rfl a.fail d.fail
  have r : c.repairSet 36 = L.keySet := key.symm
  obtain ⟨p,q⟩ := L.parts le_rfl (by decide) ok
  rw [ordinary36 a.models d.models] at p
  change c.freshSet 36 s = _ at f
  refine ⟨⟨by rw [o,r,f];exact p,by rw [r,f];exact q,dis⟩,⟨?_,?_⟩,o⟩
  · exact fun i hi => ((wordEntry L 36 M x true e).trimRole i hi).symm
  exact fun i hi => ((wordEntry L 40 N y false e).trimRole i hi).symm

theorem ledgerSets40 (L : Lists 40 k r b s) (ok : needed 40 k r b s)
    (d : WordWitness 40 k r b s 40 l y N)
    (f : (from40 L y N e).freshSet 40 s = newcomer k r b s) :
    let c := from40 L y N e
    c.Partition 40 s ∧ c.repairMatch 40 e ∧ c.ordinaryLabels 40 = active s y := by
  intro c
  have o : c.ordinaryLabels 40 = active s y := (activeDecomp s y false).1
  have no : failureAt 40 k r b s 36 0 := by
    intro i hi
    simp [missed,show ¬40 ≤ 36+i by omega]
  have key := (L.wordSplit (by decide) no d.fail).1
  have emp : L.owners 36 (failedSlots 0) = ∅ := by
    rw [show failedSlots 0 = [] by decide]
    simp [Lists.owners]
  have r : c.repairSet 40 = L.keySet := by
    rw [key,emp]
    rfl
  obtain ⟨p,q⟩ := L.parts (by decide) (by decide) ok
  rw [ordinary40 d.models] at p
  change c.freshSet 40 s = _ at f
  have empty : c.firstRepairs 40 = ∅ := rfl
  refine ⟨⟨by rw [o,r,f];exact p,by rw [r,f];exact q,by simp [empty]⟩,⟨?_,?_⟩,o⟩
  · simp [empty]
  exact fun i hi => ((wordEntry L 40 N y false e).trimRole i hi).symm

#print axioms ledgerSets36
#print axioms ledgerSets40
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

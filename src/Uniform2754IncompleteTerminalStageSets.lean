import Uniform2754IncompleteTerminalPartitionSets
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
def stages : Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n) → Prop
  | s, [], F => s = F
  | s, v::L, F => v ⊆ s ∧ stages (s \ v) L F

theorem Parts.cons {a c F : Finset (Fin n)} {L : List (Finset (Fin n))}
    (p : Parts s a c) (h : stages c L F) : stages s (a::L) F := by
  rw [stages,p.rest]
  exact ⟨p.sub,h⟩

theorem Parts.refineLeft {a c d e : Finset (Fin n)} (p : Parts s a c) (q : Parts a d e) :
    Parts s d (e ∪ c) ∧ Parts (e ∪ c) e c := by
  rw [q.1] at p
  exact p.unpack q.2

theorem Parts.sizes {a c : Finset (Fin n)} (p : Parts s a c) (u : Finset (Fin n)) :
    s.card = a.card + c.card ∧ (s ∩ u).card = (a ∩ u).card + (c ∩ u).card := by
  rw [p.1,card_union_of_disjoint p.2,union_inter_distrib_right]
  exact ⟨rfl,card_union_of_disjoint (p.2.mono inter_subset_left inter_subset_left)⟩

namespace Lists
variable {x y : Fin n → Choice} {M N : ℕ}

theorem stages36 (L : Lists 36 k r b s) (ok : needed 36 k r b s)
    (a : modelsAt k r b s 36 x) (d : modelsAt k r b s 40 y)
    (m : failureAt 36 k r b s 36 M) (v : failureAt 36 k r b s 40 N) :
    stages s [active s x,L.owners 36 (failedSlots M),added s y false,
      L.owners 40 (failedSlots N)] (newcomer k r b s) := by
  obtain ⟨p,q⟩ := L.parts le_rfl (by decide) ok
  rw [ordinary36 a d] at p
  obtain ⟨p₁,p₂⟩ := p.unpack (addedDisjoint a d)
  obtain ⟨q₁,q₂⟩ := q.refineLeft (L.wordSplit le_rfl m v)
  obtain ⟨z₁,z₂⟩ := p₂.swap q₁
  exact p₁.cons (z₁.cons (z₂.cons (q₂.cons rfl)))

theorem stages40 (L : Lists 40 k r b s) (ok : needed 40 k r b s)
    (d : modelsAt k r b s 40 y) (v : failureAt 40 k r b s 40 N) :
    stages s [prior s y false,added s y false,L.owners 40 (failedSlots N)]
      (newcomer k r b s) := by
  have m : failureAt 40 k r b s 36 0 := by
    intro i hi
    simp [missed,show ¬40 ≤ 36+i by omega]
  have key := (L.wordSplit (by decide) m v).1
  have emp : L.owners 36 (failedSlots 0) = ∅ := by
    rw [show failedSlots 0 = [] by decide]
    simp [owners]
  rw [emp,empty_union] at key
  obtain ⟨p,q⟩ := L.parts (by decide) (by decide) ok
  rw [ordinary40 d] at p
  have decomp := activeDecomp s y false
  obtain ⟨p₁,p₂⟩ := p.refineLeft (show Parts (active s y) _ _ from ⟨decomp.1.symm,decomp.2⟩)
  rw [←key]
  exact p₁.cons (p₂.cons (q.cons rfl))

#print axioms stages36
#print axioms stages40
end Lists
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

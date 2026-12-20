import Uniform2754IncompleteWaveForcedGuard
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}

namespace Forced
theorem exhaust (L : Lists 36 k r b s) (ok : Forced k r b s) {i : Fin n} (hi : i ∈ s) :
    Terminal.ordinary 36 k r (b i) ∨ Terminal.fresh k r (b i) ∨ L.marks i := by
  by_contra h
  apply ok.needed i hi (fun a => h (.inl (incomingOrdinary a)))
  constructor
  · intro a
    obtain ⟨l,m,g⟩ := ok.pass.1 a
    refine ⟨l,mem_erase.mpr ⟨?_,m⟩,g⟩
    rintro rfl
    exact h ((guardCase (by decide) g).imp_right Or.inl)
  intro j lo hj
  by_cases d : ∃ l ∈ s, directBit k r (b l) j
  · obtain ⟨l,m,u⟩ := d
    refine Or.inl ⟨l,mem_erase.mpr ⟨?_,m⟩,u⟩
    rintro rfl
    exact h (.inl (directActive lo hj u))
  refine Or.inr ⟨L.row j,L.present j ⟨lo,hj,d⟩,?_⟩
  intro m hm
  exact mem_erase.mpr ⟨fun e => h (.inr (.inr ⟨j,m,hm,e⟩)),(L.support j m hm).1⟩

theorem parts (L : Lists 36 k r b s) (ok : Forced k r b s) :
    Parts s (ordinarySet 36 k r b s) (L.keySet ∪ newcomer k r b s) ∧
    Parts (L.keySet ∪ newcomer k r b s) L.keySet (newcomer k r b s) := by
  have out (i) (h : i ∈ L.keySet) := L.separate le_rfl ((L.memKeys le_rfl).mp h)
  refine ⟨⟨?_,?_⟩,rfl,?_⟩
  · ext i
    have a : L.marks i → i ∈ s := by
      rintro ⟨j,m,hm,rfl⟩
      exact (L.support j m hm).1
    have h := fun hi : i ∈ s => exhaust L ok hi
    simp only [ordinarySet,newcomer,mem_filter,mem_union,L.memKeys le_rfl]
    tauto
  · apply disjoint_left.mpr
    intro i hi hx
    have a := (mem_filter.mp hi).2
    exact (mem_union.mp hx).elim (fun h => (out i h).1 a)
      (fun h => freshQuietAt le_rfl (mem_filter.mp h).2 a)
  exact disjoint_left.mpr fun i hi hx => (out i hi).2 (mem_filter.mp hx).2

variable {x y : Fin n → Choice} {M N : ℕ}

theorem stages36 (L : Lists 36 k r b s) (ok : Forced k r b s)
    (a : modelsAt k r b s 36 x) (d : modelsAt k r b s 40 y)
    (m : failureAt 36 k r b s 36 M) (v : failureAt 36 k r b s 40 N) :
    stages s [prior s x false,Terminal.added s x false,L.owners 36 (failedSlots M),Terminal.added s y false,
      L.owners 40 (failedSlots N)] (newcomer k r b s) := by
  obtain ⟨p,q⟩ := parts L ok
  rw [ordinary36 a d] at p
  obtain ⟨p₁,p₂⟩ := p.unpack (addedDisjoint a d)
  obtain ⟨q₁,q₂⟩ := q.refineLeft (L.wordSplit le_rfl m v)
  obtain ⟨z₁,z₂⟩ := p₂.swap q₁
  rw [←(activeDecomp s x false).1] at p₁
  obtain ⟨a₁,a₂⟩ := p₁.unpack (activeDecomp s x false).2
  exact a₁.cons (a₂.cons (z₁.cons (z₂.cons (q₂.cons rfl))))

#print axioms stages36
end Forced
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

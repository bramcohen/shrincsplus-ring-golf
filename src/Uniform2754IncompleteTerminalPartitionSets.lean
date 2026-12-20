import Uniform2754IncompleteTerminalOrdinarySets
import Uniform2754IncompleteTerminalGuard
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
def Parts (s a b : Finset (Fin n)) := s = a ∪ b ∧ Disjoint a b

namespace Parts
variable {a c d e : Finset (Fin n)}

theorem sub (p : Parts s a c) : a ⊆ s := by
  rw [p.1]
  exact subset_union_left

theorem rest (p : Parts s a c) : s \ a = c := by
  ext i
  have h : i ∈ c → i ∉ a := fun hc ha => disjoint_left.mp p.2 ha hc
  rw [p.1,mem_sdiff,mem_union]
  tauto

theorem commute (p : Parts s a c) : Parts s c a :=
  ⟨p.1.trans (union_comm _ _),p.2.symm⟩

theorem unpack (p : Parts s (a ∪ c) d) (h : Disjoint a c) :
    Parts s a (c ∪ d) ∧ Parts (c ∪ d) c d := by
  have z := disjoint_union_left.mp p.2
  exact ⟨⟨p.1.trans (union_assoc ..),disjoint_union_right.mpr ⟨h,z.1⟩⟩,rfl,z.2⟩

theorem swap (p : Parts s a c) (h : Parts c d e) :
    Parts s d (a ∪ e) ∧ Parts (a ∪ e) a e := by
  have z := p.2
  rw [h.1] at z
  obtain ⟨l,r⟩ := disjoint_union_right.mp z
  exact ⟨⟨by rw [p.1,h.1,union_left_comm],disjoint_union_right.mpr ⟨l.symm,h.2⟩⟩,rfl,r⟩

end Parts

theorem Lists.parts (L : Lists B k r b s) (lo : 36 ≤ B) (stop : B < 44)
    (ok : needed B k r b s) :
    Parts s (ordinarySet B k r b s) (L.keySet ∪ newcomer k r b s) ∧
    Parts (L.keySet ∪ newcomer k r b s) L.keySet (newcomer k r b s) := by
  have out (i) (h : i ∈ L.keySet) := L.separate lo ((L.memKeys lo).mp h)
  refine ⟨⟨?_,?_⟩,rfl,?_⟩
  · ext i
    have a : L.marks i → i ∈ s := by
      rintro ⟨j,m,hm,rfl⟩
      exact (L.support j m hm).1
    have h := fun hi : i ∈ s => L.exhaust stop ok hi
    simp only [ordinarySet,newcomer,mem_filter,mem_union,L.memKeys lo]
    tauto
  · apply disjoint_left.mpr
    intro i hi hx
    have a := (mem_filter.mp hi).2
    exact (mem_union.mp hx).elim (fun h => (out i h).1 a)
      (fun h => freshQuietAt lo (mem_filter.mp h).2 a)
  exact disjoint_left.mpr fun i hi hx => (out i hi).2 (mem_filter.mp hx).2

#print axioms Lists.parts
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

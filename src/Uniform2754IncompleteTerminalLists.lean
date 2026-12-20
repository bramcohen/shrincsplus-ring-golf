import Uniform2754IncompleteTerminalPartition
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
def missed (B : ℕ) (k : Fin 3) (r : Ticket) (b : Bucket n) (s : Finset (Fin n)) (j : ℕ) :=
  B ≤ j ∧ j < 44 ∧ ¬∃ i ∈ s, directBit k r (b i) j

structure Lists (B : ℕ) (k : Fin 3) (r : Ticket) (b : Bucket n) (s : Finset (Fin n)) where
  row : ℕ → List (Mark (Fin n))
  present : ∀ j, missed B k r b s j → repair k r b j (row j)
  support : ∀ j, ∀ m ∈ row j, m.key ∈ s ∧ missed B k r b s j

theorem build (ok : passes B k r b s) : Nonempty (Lists B k r b s) := by
  have go (j : ℕ) : ∃ xs : List (Mark (Fin n)),
      (missed B k r b s j → repair k r b j xs) ∧
      ∀ m ∈ xs, m.key ∈ s ∧ missed B k r b s j := by
    by_cases a : missed B k r b s j
    · obtain ⟨xs,p,h⟩ := (ok.2 j a.1 a.2.1).resolve_left a.2.2
      exact ⟨xs,fun _ => p,fun m hm => ⟨h m hm,a⟩⟩
    exact ⟨[],fun v => (a v).elim,by simp⟩
  choose row h using go
  exact ⟨⟨row,fun j => (h j).1,fun j => (h j).2⟩⟩

namespace Lists
variable (L : Lists B k r b s)
def marks (i : Fin n) := ∃ j, ∃ m ∈ L.row j, m.key = i

theorem exhaust (stop : B < 44) (ok : needed B k r b s) {i : Fin n} (hi : i ∈ s) :
    ordinary B k r (b i) ∨ fresh k r (b i) ∨ L.marks i := by
  by_contra h
  apply ok.2 i hi
  constructor
  · intro a
    obtain ⟨l,m,g⟩ := ok.1.1 a
    refine ⟨l,mem_erase.mpr ⟨?_,m⟩,g⟩
    rintro rfl
    exact h ((guardCase stop g).imp_right Or.inl)
  intro j lo hj
  by_cases d : ∃ l ∈ s, directBit k r (b l) j
  · obtain ⟨l,m,u⟩ := d
    refine Or.inl ⟨l,mem_erase.mpr ⟨?_,m⟩,u⟩
    rintro rfl
    exact h (.inl (directActive lo hj u))
  refine Or.inr ⟨L.row j,L.present j ⟨lo,hj,d⟩,?_⟩
  intro m hm
  exact mem_erase.mpr ⟨fun e => h (.inr (.inr ⟨j,m,hm,e⟩)),(L.support j m hm).1⟩

theorem separate (lo : 36 ≤ B) {i : Fin n} (mark : L.marks i) :
    ¬ordinary B k r (b i) ∧ ¬fresh k r (b i) := by
  obtain ⟨j,m,hm,rfl⟩ := mark
  have a := (L.support j m hm).2
  have p := L.present j a
  exact ⟨repairQuiet lo a.1 a.2.1 p hm,fun f => noGuard (lo.trans a.1) a.2.1 p hm f.1⟩

end Lists
#print axioms Lists.exhaust
#print axioms Lists.separate
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

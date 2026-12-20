import Uniform2754IncompleteTerminalGuardCharge
import Uniform2754IncompleteTerminalAttach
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
variable {M N : ℕ} {x y : Fin n → Choice} {m l : MaskRow s} {e w : Shape n}
    {T : Finset (Fin n)}

theorem fit36 (L : Lists 36 k r b s) (ok : needed 36 k r b s)
    (eq : e.1 = readBits r 36 (46-36)) (cs : ∀ i ∈ s, contact k 36 r (b i) (e.2 i))
    (off : ∀ i ∉ s, e.2 i = ⟨0,0,[]⟩)
    (a : WordWitness 36 k r b s 36 m x M) (d : WordWitness 36 k r b s 40 l y N)
    (f : (from36 L x y M N e).freshSet 36 s = newcomer k r b s)
    (sub : T ⊆ survivor k r b s) (g : guardShape k r b T (newcomer k r b s) w)
    (freshEq : ∀ i ∈ newcomer k r b s, e.2 i = reframe 36 e.1 (w.2 i))
    (p : ℕ → ℚ≥0 × ℚ≥0) (U : Finset (Fin n)) :
    (from36 L x y M N e).Fits p 36 (readBits r 36 (44-36)) s U T w e := by
  obtain ⟨sets,rep,o⟩ := ledgerSets36 L ok a d f
  have t : T ⊆ liveSet (active s y) y := by rwa [←survivorEq d.models]
  have two (i) (hi : i ∈ T) : (w.2 i).bits = readBits (b i) 44 2 :=
    congrArg Role.bits (g.2.2.1 i hi)
  refine ⟨sets,rep,by rw [eq,g.1,splitTarget (by decide : 36 ≤ 44)],
    by rw [eq];exact (readBitsOk ..).1,off,by rw [f];exact freshEq,?_,?_,?_,?_⟩
  · rw [o,activeUnion a.models d.models]
    exact (t.trans (filter_subset ..)).trans subset_union_right
  · exact fun i hi => (congrArg List.length (two i hi)).trans (readBitsOk ..).1
  · rw [o]
    exact tails36 eq a.models d.models cs t two
  rw [o,Ledger.prices,if_pos rfl,Ledger.early]
  have v : (from36 L x y M N e).first.arrivals = active s x := paidAdded s x
  rw [v]
  exact heads36 p U e.1 a.models d.models

theorem fit40 (L : Lists 40 k r b s) (ok : needed 40 k r b s)
    (eq : e.1 = readBits r 40 (46-40)) (cs : ∀ i ∈ s, contact k 40 r (b i) (e.2 i))
    (off : ∀ i ∉ s, e.2 i = ⟨0,0,[]⟩)
    (d : WordWitness 40 k r b s 40 l y N)
    (f : (from40 L y N e).freshSet 40 s = newcomer k r b s)
    (sub : T ⊆ survivor k r b s) (g : guardShape k r b T (newcomer k r b s) w)
    (freshEq : ∀ i ∈ newcomer k r b s, e.2 i = reframe 40 e.1 (w.2 i))
    (p : ℕ → ℚ≥0 × ℚ≥0) (U : Finset (Fin n)) :
    (from40 L y N e).Fits p 40 (readBits r 40 (44-40)) s U T w e := by
  obtain ⟨sets,rep,o⟩ := ledgerSets40 L ok d f
  have t : T ⊆ liveSet (active s y) y := by rwa [←survivorEq d.models]
  have two (i) (hi : i ∈ T) : (w.2 i).bits = readBits (b i) 44 2 :=
    congrArg Role.bits (g.2.2.1 i hi)
  refine ⟨sets,rep,by rw [eq,g.1,splitTarget (by decide : 40 ≤ 44)],
    by rw [eq];exact (readBitsOk ..).1,off,by rw [f];exact freshEq,?_,?_,?_,?_⟩
  · rw [o]
    exact t.trans (filter_subset ..)
  · exact fun i hi => (congrArg List.length (two i hi)).trans (readBitsOk ..).1
  · rw [o]
    exact tails40 eq d.models cs t two
  rw [o]
  exact heads40 p U e.1 s y

#print axioms fit36
#print axioms fit40
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

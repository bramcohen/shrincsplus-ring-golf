import Uniform2754IncompleteTerminalWordWitness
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

theorem physical36 (L : Lists 36 k r b s) (small : n ≤ 28) (ok : needed 36 k r b s)
    (eq : e.1 = readBits r 36 (46-36)) (cs : ∀ i ∈ s, contact k 36 r (b i) (e.2 i))
    (a : WordWitness 36 k r b s 36 m x M) (d : WordWitness 36 k r b s 40 l y N)
    (U : Finset (Fin n)) :
    let X := wordEntry L 36 M x true e
    let Y := wordEntry L 40 N y false e
    X.valid 36 e.1 36 true ∅ s U ∧
    X.next ∅ = prior s y false ∧
    Y.valid 36 e.1 40 false (X.next ∅) (X.remaining s) U ∧
    Y.remaining (X.remaining s) = newcomer k r b s ∧
    Y.next (X.next ∅) = survivor k r b s := by
  intro X Y
  have h := L.stages36 ok a.models d.models a.fail d.fail
  simp only [stages,←paidAdded s x] at h
  obtain ⟨v,u,z,t,f⟩ := h
  have first := a.valid L le_rfl small eq cs U s true v u
  rw [paidPrior] at first
  have next : X.next ∅ = prior s y false := by
    rw [←paidPrior s x,priorEq a.models d.models]
    exact wordEntryNext ..
  refine ⟨first,next,?_,f,?_⟩
  · rw [next]
    exact d.valid L (by decide) small eq cs U (X.remaining s) false z t
  rw [next,survivorEq d.models]
  exact wordEntryNext ..

theorem physical40 (L : Lists 40 k r b s) (small : n ≤ 28) (ok : needed 40 k r b s)
    (eq : e.1 = readBits r 40 (46-40)) (cs : ∀ i ∈ s, contact k 40 r (b i) (e.2 i))
    (d : WordWitness 40 k r b s 40 l y N) (U : Finset (Fin n)) :
    let K := prior s y false
    let Y := wordEntry L 40 N y false e
    K ⊆ s ∧ Y.valid 40 e.1 40 false K (s \ K) U ∧
    Y.remaining (s \ K) = newcomer k r b s ∧ Y.next K = survivor k r b s := by
  intro K Y
  have h := L.stages40 ok d.models d.fail
  simp only [stages] at h
  obtain ⟨v,z,t,f⟩ := h
  refine ⟨v,d.valid L (by decide) small eq cs U (s \ K) false z t,f,?_⟩
  rw [survivorEq d.models]
  exact wordEntryNext ..

#print axioms physical36
#print axioms physical40
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

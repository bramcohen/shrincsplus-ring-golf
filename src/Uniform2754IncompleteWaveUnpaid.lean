import Uniform2754IncompleteWaveForcedParts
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
variable {k : Fin 3} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {M N : ℕ} {x y : Fin n → Choice} {m l : MaskRow s} {e : Shape n}

theorem unpaid36 (L : Lists 36 k r b s) (small : n ≤ 28) (ok : Forced k r b s)
    (eq : e.1 = readBits r 36 (46-36)) (cs : ∀ i ∈ s, contact k 36 r (b i) (e.2 i))
    (a : WordWitness 36 k r b s 36 m x M) (d : WordWitness 36 k r b s 40 l y N) :
    let K := incoming k r b
    let S := s \ K
    let X := (wordEntry L 36 M x false e).trim
    let Y := (wordEntry L 40 N y false e).trim
    X.valid 36 (readBits r 36 8) 36 false K S ∅ ∧
    X.next K = prior s y false ∧
    Y.valid 36 (readBits r 36 8) 40 false (X.next K) (X.remaining S) ∅ ∧
    Y.remaining (X.remaining S) = newcomer k r b s ∧
    Y.next (X.next K) = survivor k r b s := by
  dsimp only
  rw [←ok.priorEq a.models]
  have h := Forced.stages36 L ok a.models d.models a.fail d.fail
  simp only [stages] at h
  obtain ⟨_,v,u,z,t,f⟩ := h
  have first := a.valid L le_rfl small eq cs ∅ (s \ prior s x false) false v u
  have second := d.valid L (by decide) small eq cs ∅
    ((wordEntry L 36 M x false e).remaining (s \ prior s x false)) false z t
  rw [eq,splitTarget (by decide : 36 ≤ 44)] at first second
  have len := (readBitsOk r 36 (44-36)).1
  have nx : (wordEntry L 36 M x false e).trim.next (prior s x false) = prior s y false := by
    rw [Terminal.priorEq a.models d.models]
    exact wordEntryNext 36 M x L false e
  refine ⟨Entry.validTrim (Entry.prefix len le_rfl (by decide) first),nx,?_,f,?_⟩
  · rw [nx]
    exact Entry.validTrim (Entry.prefix len (by decide) (by decide) second)
  rw [nx,survivorEq d.models]
  exact wordEntryNext 40 N y L false e

#print axioms unpaid36
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

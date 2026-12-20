import Uniform2754IncompleteTerminalGuardTails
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
variable {x y : Fin n → Choice} {T : Finset (Fin n)} {w e : Shape n}
local instance : DecidableEq Role := Classical.typeDecidableEq _

theorem survivorEq (d : modelsAt k r b s 40 y) :
    survivor k r b s = liveSet (active s y) y := by
  ext i
  simp only [survivor,active,liveSet,mem_filter]
  constructor
  · rintro ⟨m,a⟩
    have l := (boundary (d i m)).2.1.mpr a
    refine ⟨⟨m,?_⟩,l⟩
    intro eq
    rw [eq] at l
    contradiction
  rintro ⟨⟨m,_⟩,a⟩
  exact ⟨m,(boundary (d i m)).2.1.mp a⟩

theorem lastTail {i : Fin n} (a : Role)
    (sub : T ⊆ liveSet (active s y) y)
    (two : ∀ j ∈ T, (w.2 j).bits = readBits (b j) 44 2)
    (d : modelsAt k r b s 40 y) :
    appendBits a (suffixBits 40 (y i).1 (b i)) ∈
      extensions a (46-endPos 40 (y i).1) (guardTail T w i) := by
  rw [guardTail]
  split
  · rename_i h
    obtain ⟨m,l⟩ := mem_filter.mp (sub h)
    rw [extensions,mem_singleton,two i h,suffixBits,endPosLive (d i (mem_filter.mp m).1).1 l]
  exact exMem ..

def lastHeads (B : ℕ) (bs : List Bool) (y : Fin n → Choice) (i : Fin n) :=
  runHead B bs 40 (y i).1

def lastLengths (y : Fin n → Choice) (i : Fin n) := 46-endPos 40 (y i).1

theorem tails40 (eq : e.1 = readBits r 40 (46-40)) (d : modelsAt k r b s 40 y)
    (cs : ∀ i ∈ s, contact k 40 r (b i) (e.2 i)) (sub : T ⊆ liveSet (active s y) y)
    (two : ∀ j ∈ T, (w.2 j).bits = readBits (b j) 44 2) :
    hasTails (active s y) T w (lastHeads 40 e.1 y) (lastLengths y) e := by
  intro i hi
  obtain ⟨m,a⟩ := mem_filter.mp hi
  rw [contactHead (by decide) le_rfl (by decide) eq (cs i m) (d i m) a (fun _ => rfl)]
  exact lastTail _ sub two d

#print axioms survivorEq
#print axioms tails40
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

import Uniform2754IncompleteWaveUnique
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
def horizon (inner : Bool) (h : ℕ) := h = 10 ∨ (inner = false ∧ h = 11)

def leftEdge (inner : Bool) : ℤ := if inner then 512 else 0

def spanUnits (inner : Bool) : ℕ := if inner then 256 else 512

def stretch (h : ℕ) : ℕ := if h = 11 then 2 else 1

def segment (inner : Bool) (h : ℕ) : Finset ℤ :=
  Ico (leftEdge inner * stretch h) (leftEdge inner * stretch h + ↑(spanUnits inner * stretch h))

def hits (inner : Bool) (h i : ℕ) (x : ℤ) :=
  ∃ z ∈ segment inner h, FrameOf.covers i x h z

def present (f : FrameOf) (p : Tapes (Fin n)) (t : ℕ) (inner : Bool) (h i : ℕ)
    (x : ℤ) (a : Fin n) := i < h ∧ f.marker p t i x a ∧ hits inner h i x

def edge (inner : Bool) (i : ℕ) (x : ℤ) : Prop :=
  if inner then 2*x = size i ∨ 4*x = 3*size i else x = 0 ∨ 2*x = size i

def tier (inner : Bool) (i : ℕ) (x : ℤ) : ℕ :=
  if i ≤ inner.toNat then 0 else if edge inner i x then i+1 else i

variable {inner : Bool} {i j : ℕ} {x y : ℤ} {a : Fin n}

theorem hitsHalf (time : horizon false h) (hi : i < h) (hit : hits false h i x) :
    2*x ≤ size i := by
  obtain ⟨z,m,c⟩ := hit
  rcases time with rfl | ⟨_,rfl⟩ <;> interval_cases i <;>
    norm_num [segment,leftEdge,spanUnits,stretch,FrameOf.covers,size] at m c ⊢ <;> omega

theorem presentUnique (time : horizon inner h)
    (u : present f p t inner h i x a) (v : present f p t inner h j y a) :
    i = j ∧ x = y := by
  obtain ⟨hi,mi,xi⟩ := u
  obtain ⟨hj,mj,xj⟩ := v
  cases inner
  · have hh : h ≤ 11 := by unfold horizon at time; omega
    exact oneHalf mi mj (by omega) (by omega) (hitsHalf time hi xi) (hitsHalf time hj xj)
  have hh : h = 10 := by simp [horizon] at time; exact time
  exact FrameOf.oneMark mi mj (by omega) (by omega)

#print axioms presentUnique
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

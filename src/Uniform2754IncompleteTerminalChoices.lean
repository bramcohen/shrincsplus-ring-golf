import Uniform2754IncompleteTerminalFirst
import Uniform2754IncompleteTerminalMarker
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
local instance : DecidableEq Role := Classical.typeDecidableEq _
set_option synthInstance.maxHeartbeats 140000

def initial (bits : List Bool) : Role := ⟨0,0,bits⟩
def centers (B : ℕ) := (words (46-B)).image initial
def choices (B : ℕ) (bs : List Bool) (j : ℕ) (a : Event) :=
  (words (45-j)).image (activation B bs j a)

theorem centerSum (B : ℕ) : (∑ a ∈ centers B, (1:ℚ)/2^a.bits.length) ≤ 1 := by
  have inj : Function.Injective initial := fun _ _ eq => congrArg Role.bits eq
  rw [centers,sum_image inj.injOn]
  exact wordsSum _

theorem choiceSum (B : ℕ) (bs : List Bool) (j : ℕ) (a : Event) :
    (∑ v ∈ choices B bs j a, (1:ℚ)/2^v.bits.length) ≤ 1/2 := by
  have inj : Function.Injective (activation B bs j a) := by
    intro b c e
    exact congrArg (fun v : Role => v.bits.tail) e
  rw [choices,sum_image inj.injOn]
  calc
    _ = (∑ u ∈ words (45-j), (1:ℚ)/2^u.length) / 2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro u _
      change (1:ℚ)/2^(u.length+1) = _
      rw [pow_succ]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (wordsSum _) (by norm_num)

theorem choiceMem {x : Ticket} {v : Role} {bs : List Bool}
    (lo : 36 ≤ B) (z : contact k B r x v) (eq : bs = readBits r B (46-B))
    (act : ordinary B k r x) :
    ((Event.path k x).site B = (Event.path k r).site B ∧ v ∈ centers B) ∨
    ∃ j, hits k B r x j ∧ v ∈ choices B bs j (Reentry.event (Event.path k x) (Event.path k r) j) := by
  rcases first lo z eq act with ⟨c,rfl,_⟩|⟨_,j,h,rfl,_⟩
  · exact Or.inl ⟨c,mem_image_of_mem initial (wordsMem (readBitsOk x B (46-B)).1)⟩
  exact Or.inr ⟨j,h,mem_image_of_mem (activation B bs j _) (wordsMem (readBitsOk x (j+1) (45-j)).1)⟩

#print axioms choiceMem
#print axioms choiceSum
#print axioms centerSum
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

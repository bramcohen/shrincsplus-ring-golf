import Uniform2754IncompleteTerminalPair
import Uniform2754IncompleteTerminalMissed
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
variable {d : DrawRanks n} {i : s}

def retained (B : ℕ) (r : Ticket) (b : Bucket n) (s : Finset (Fin n)) (d : DrawRanks n) :=
  sameLate (B/4) r.2 d.1 ∧ ∀ i : s, sameLate (B/4) (b i.val).2 (d.2 i.val)

theorem retained.nine (h : retained B r b s d) (lo : B ≤ 36) (i : s) :
    (compare9 s d i).val = physicalMask 9 r (b i.val) := by
  have hr := h.1.2 ⟨9,by decide⟩ (by change B/4 ≤ 9; omega)
  have hx := (h.2 i).2 ⟨9,by decide⟩ (by change B/4 ≤ 9; omega)
  simp only [physicalMask,dif_pos (by decide : 9 < 11),hr,hx]
  rfl

theorem retained.ten (h : retained B r b s d) (lo : B ≤ 40) (i : s) :
    (compare10 s d i).val = physicalMask 10 r (b i.val) := by
  have hr := h.1.2 ⟨10,by decide⟩ (by change B/4 ≤ 10; omega)
  have hx := (h.2 i).2 ⟨10,by decide⟩ (by change B/4 ≤ 10; omega)
  simp only [physicalMask,dif_pos (by decide : 10 < 11),hr,hx]
  rfl

theorem retained.last (h : retained B r b s d) :
    guardColumn s d none = GuardTile.digit r.2 ∧
      ∀ i : s, guardColumn s d (some i) = GuardTile.digit (b i.val).2 := by
  constructor
  · exact congrArg PhysicalRanks.rankEquiv.symm h.1.1.symm
  intro i
  exact congrArg PhysicalRanks.rankEquiv.symm (h.2 i).1.symm

#print axioms retained.nine
#print axioms retained.ten
#print axioms retained.last
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

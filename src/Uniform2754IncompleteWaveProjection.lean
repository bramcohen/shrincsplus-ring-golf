import Uniform2754IncompleteWaveMasks
import Uniform2754IncompleteTerminalLate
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
open _root_.Uniform2754.IncompleteLaw (spec28 spec32)
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {d : DrawRanks n} {e : Shape n}

theorem seven (h : retained B r b s d) (lo : B ≤ 28) (i : s) :
    (compare7 s d i).val = physicalMask 7 r (b i.val) := by
  have hr := h.1.2 ⟨7,by decide⟩ (by change B/4 ≤ 7; omega)
  have hx := (h.2 i).2 ⟨7,by decide⟩ (by change B/4 ≤ 7; omega)
  simp only [physicalMask,dif_pos (by decide : 7 < 11),hr,hx]
  rfl

theorem eight (h : retained B r b s d) (lo : B ≤ 32) (i : s) :
    (compare8 s d i).val = physicalMask 8 r (b i.val) := by
  have hr := h.1.2 ⟨8,by decide⟩ (by change B/4 ≤ 8; omega)
  have hx := (h.2 i).2 ⟨8,by decide⟩ (by change B/4 ≤ 8; omega)
  simp only [physicalMask,dif_pos (by decide : 8 < 11),hr,hx]
  rfl

def realized (k : Fin 3) (B : ℕ) (s : Finset (Fin n)) (e : Shape n)
    (a v m l : MaskRow s) (z : EndRow s) :=
  ∃ (r : Ticket) (b : Bucket n), criterion B k r b s ∧ e.1 = readBits r B (46-B) ∧
    (∀ i : s, firstContact k B r (b i.val) (e.2 i.val)) ∧
    (∀ i ∉ s, e.2 i = ⟨0,0,[]⟩) ∧
    (B = 28 → ∀ i : s, (a i).val = physicalMask 7 r (b i.val)) ∧
    (∀ i : s, (v i).val = physicalMask 8 r (b i.val)) ∧
    (∀ i : s, (m i).val = physicalMask 9 r (b i.val)) ∧
    (∀ i : s, (l i).val = physicalMask 10 r (b i.val)) ∧
    z none = GuardTile.digit r.2 ∧ ∀ i : s, z (some i) = GuardTile.digit (b i.val).2

theorem selectedRealized (branch : B = 28 ∨ B = 32) (sel : selected k B s d e) :
    realized k B s e (compare7 s d) (compare8 s d) (compare9 s d) (compare10 s d)
      (guardColumn s d) := by
  obtain ⟨r,b,p,hr,pos,h,off⟩ := sel
  have keep : retained B r b s d := ⟨hr,fun i => (h i i.property).1⟩
  exact ⟨r,b,p,pos,fun i => (h i i.property).2,off,fun he => seven keep he.le,
    eight keep (by omega),keep.nine (by omega),keep.ten (by omega),keep.last⟩

#print axioms selectedRealized
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

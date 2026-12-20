import Uniform2754IncompleteWaveMarker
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

def markBase (B : ℕ) (bs : List Bool) (j d : ℕ) (L : ℤ) (N : ℕ) : ℕ :=
  (markHead B bs j d (if !(turnAt B (origin bs) j) then L+N-1 else L)).offset.toNat

theorem markStrip (B : ℕ) (bs : List Bool) (j d : ℕ) {L x : ℤ} {N : ℕ}
    (lo : L ≤ x) (hi : x < L+N) :
    ∃ z : Fin N, Geometry.same (markHead B bs j d x).offset
      (↑(markBase B bs j d L N+z.val : ℕ)) := by
  cases e : turnAt B (origin bs) j
  · refine ⟨⟨(L+N-1-x).toNat,by omega⟩,?_⟩
    simp only [Geometry.same,markBase,markHead,Terminal.offset,e,Bool.not_false,
      if_true,Int.natCast_add]
    omega
  refine ⟨⟨(x-L).toNat,by omega⟩,?_⟩
  simp only [Geometry.same,markBase,markHead,Terminal.offset,e,Bool.not_true,
    Bool.false_eq_true,if_false,Int.natCast_add]
  omega

#print axioms markStrip
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

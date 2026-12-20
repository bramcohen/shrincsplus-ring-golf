import Uniform2754IncompleteTerminalNamed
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
namespace Terminal
variable {s u : Finset (Fin n)} {m : ℕ} {e : Shape n}

def Layout.fits (z : Layout s u m) (e : Shape n) :=
  (∀ i, z.2.2.2 i = e.2 (orderedName z.2.1 i)) ∧
    univ.image (orderedName z.2.1) = s

theorem Layout.recover {z : Layout s u m} {e' : Shape n} (a : Layout.fits z e)
    (b : Layout.fits z e') : ∀ i ∈ s, e.2 i = e'.2 i := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp (show i ∈ univ.image (orderedName z.2.1) by rwa [a.2])
  exact (a.1 j).symm.trans (b.1 j)

theorem Layout.billEq (p : ℕ → ℚ≥0 × ℚ≥0) {z : Layout s u m} (a : Layout.fits z e) :
    Layout.bill p z = ∏ i ∈ s, unitFee p (decide (i ∈ u)) (e.2 i) := by
  have inj : Function.Injective (orderedName z.2.1) := by
    intro i j h
    exact z.2.1.val.injective ((number s).symm.injective (Subtype.ext h))
  have tag (i : Fin m) : orderedName z.2.1 i ∈ u ↔ i ∈ z.1 := by
    have h := numbered (u:=u) ((number s).symm (z.2.1.val i))
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans (z.2.1.property i)
  have h := prod_image (f:=fun i => unitFee p (decide (i ∈ u)) (e.2 i))
    (s:=univ) inj.injOn
  rw [a.2] at h
  rw [h,Layout.bill]
  apply prod_congr rfl
  intro i _
  simp only [a.1,GuardTile.flags,tag]

#print axioms Layout.recover
#print axioms Layout.billEq
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

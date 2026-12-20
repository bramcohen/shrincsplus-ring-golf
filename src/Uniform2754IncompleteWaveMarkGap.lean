import Uniform2754IncompleteWaveCone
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
variable {k : Fin 3} {i C g d : ℕ} {r x : Ticket} {v : Role} {y : ℤ}

theorem markGap (time : i+1+g=C) (land : Landing k C r x v)
    (mark : Partial.markAt (Event.path k x) (Event.path k r) i d y)
    (small : d ≤ 8) (proper : y < size d ∨ d < g) :
    9 ≤ g+v.lag ∧ (g+v.lag = 9 → y = 0) := by
  obtain ⟨z,lo,hi,hit⟩ := slotCone time land
  have h := Partial.coexist (a:=Event.path k x) (i:=i+1) mark.2.2 hit
  exact (laterMarker small mark.1 mark.2.1 lo hi h).resolve_left (by omega)

theorem centralGap (time : i+1+g=C) (land : Landing k C r x v)
    {inner : Bool} (opt : inner = true → 0 < g)
    (mark : Partial.markAt (Event.path k x) (Event.path k r) i d inner.toNat)
    (small : d ≤ inner.toNat) :
    9 ≤ g+v.lag ∧ (inner = true → 10 ≤ g+v.lag) := by
  have m : d ≤ 1 := small.trans (by cases inner <;> decide)
  have a := markGap time land mark (by omega) (by
    cases inner
    · exact Or.inl (by change (0:ℤ) < size d; have := size_pos d; omega)
    have := opt rfl
    interval_cases d <;> simp [size]; omega)
  refine ⟨a.1,?_⟩
  rintro rfl
  have := a.2
  simp at this
  omega

#print axioms centralGap
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

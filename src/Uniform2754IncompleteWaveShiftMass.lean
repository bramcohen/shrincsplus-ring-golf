import Uniform2754IncompleteWaveUnspent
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
variable {k : Fin 3} {B C d : ℕ} {bs : List Bool} {P Q : Role → Prop} {price : ℚ}

theorem MassBound.image (base : MassBound P price) (f : Role → Role)
    (same : ∀ w, roleMass (f w) = roleMass w) :
    MassBound (fun a => ∃ w, P w ∧ f w = a) price := by
  let _ : DecidableEq Role := Classical.typeDecidableEq _
  have h := massCover (Q:=fun a => ∃ w, P w ∧ f w = a) base (show (0:ℚ) ≤ 1 by norm_num)
    (fun a w => f w = a) (fun _ ha => ha) (by
      intro w _ D hd
      rw [one_mul,←same w,←show ∑ a ∈ ({f w} : Finset Role), roleMass a = roleMass (f w) by rw [sum_singleton]]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold roleMass; positivity)
      exact fun a ha => mem_singleton.mpr (hd a ha).2.symm)
  rwa [one_mul] at h

theorem shiftMass (lo : B ≤ C) (base : MassBound P price)
    (pick : ∀ a, Q a → ∃ r x w, P w ∧ bs = readBits r B (46-B) ∧
      tracks k ((Event.path k r).site C) C w x ∧ B+d ≤ C+w.lag ∧
      snapshotRole k B d r x = a) : MassBound Q price := by
  apply padCover (k:=k) (B:=B) (d:=d) (base.image (reframe B C bs) (reframeMass B C bs))
  intro a ha
  obtain ⟨r,x,w,hw,eq,seen,le,rfl⟩ := pick a ha
  have len := seen.1
  refine ⟨_,⟨w,hw,rfl⟩,?_,r,x,rfl,?_⟩
  · simp only [reframe]
    omega
  rw [show d+((reframe B C bs w).lag-d) = C-B+w.lag by simp only [reframe]; omega]
  exact reframeEq lo eq seen

#print axioms shiftMass
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

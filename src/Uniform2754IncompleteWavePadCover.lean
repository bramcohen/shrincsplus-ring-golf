import Uniform2754IncompleteWavePadding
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
variable {k : Fin 3} {B d : ℕ} {P : Role → Prop} {price : ℚ}

def MassBound (P : Role → Prop) (price : ℚ) :=
  ∀ D : Finset Role, (∀ a ∈ D, P a) → ∑ a ∈ D, roleMass a ≤ price

theorem massCover {Q : Role → Prop} {u : ℚ} (base : MassBound P price)
    (nn : 0 ≤ u) (F : Role → Role → Prop)
    (pick : ∀ a, Q a → ∃ w, P w ∧ F a w)
    (pay : ∀ w, P w → MassBound (fun a => Q a ∧ F a w) (u * roleMass w)) :
    MassBound Q (u * price) := by
  intro D h
  have existsW (a : D) := pick a.val (h a.val a.property)
  choose w hw using existsW
  let _ : DecidableEq Role := Classical.typeDecidableEq _
  let C := D.attach.image w
  have ok : ∀ v ∈ C, P v := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    exact (hw a).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (base C ok) nn)
  rw [mul_sum]
  apply chargeCover D C _ _ F (fun _ _ => by unfold roleMass; positivity)
  · intro a ha
    exact ⟨w ⟨a,ha⟩,mem_image_of_mem _ (mem_attach _ _),(hw ⟨a,ha⟩).2⟩
  intro v hv A sub rel
  exact pay v (ok v hv) A (fun a ha => ⟨h a (sub ha),rel a ha⟩)

theorem padCover {Q : Role → Prop} (base : MassBound P price)
    (pick : ∀ a, Q a → ∃ w, P w ∧ padded k B d (w.lag-d) a w) :
    MassBound Q price := by
  have u := massCover base (show (0:ℚ) ≤ 1 by norm_num)
    (fun a w => padded k B d (w.lag-d) a w) pick (by
      intro w _ D h
      rw [one_mul]
      exact paddingLe D (fun a ha => (h a ha).2))
  rwa [one_mul] at u

#print axioms padCover
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

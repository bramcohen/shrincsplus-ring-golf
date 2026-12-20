import Uniform2754IncompleteWaveSeparate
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
def Test.point (t : Test) (back : Prop) : ℚ≥0 :=
  match t with
  | .band _ _ _ w _ => if back then unitReturn w else w.n
  | .central _ inner date =>
    if back then (if inner then 1/512 + 2/512 else 2⁻¹ ^ (9 - (date - 35)))
    else if inner then 1/2 + 1 else 1

theorem Test.pointProd {t : Test} {w : Path} {B : ℕ} {X R : Finset (Fin n)}
    (sub : R ⊆ X) (ok : siteTest p w B t X) :
    (∏ j ∈ X, t.point (j ∈ R)) = t.fixedFee X R := by
  cases t with
  | band i inner d wt m =>
    rw [fixedFee,if_pos ok.1,←prod_sdiff sub]
    have a : ∀ j ∈ X \ R, (Test.band i inner d wt m).point (j ∈ R) = wt.n := by
      intro j hj
      simp [point,(mem_sdiff.mp hj).2]
    have b : ∀ j ∈ R, (Test.band i inner d wt m).point (j ∈ R) = unitReturn wt := by
      intro j hj
      simp [point,hj]
    rw [prod_congr rfl a,prod_congr rfl b,prod_const,prod_const,card_sdiff_of_subset sub]
  | central i inner date =>
    obtain ⟨_,j,rfl,_⟩ := ok
    by_cases hj : j ∈ R
    · have eq : R = {j} := Subset.antisymm sub (singleton_subset_iff.mpr hj)
      subst R
      simp [point,fixedFee,centralFee]
    have eq : R = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro a ha
      exact hj ((mem_singleton.mp (sub ha)) ▸ ha))
    subst R
    simp [point,fixedFee,centralFee]

#print axioms Test.pointProd
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

import Uniform2754ChainRepairGapDetailedWindow
import Alias29ContactsPairKron
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {r : H → Choice} {w : Window} {m : Mask}

def trim (w : Window) : Window := { w with x:=min 4 w.x,y:=min 4 w.y,z:=min 4 w.z }

theorem Describes.small (d : Describes b g w) : Fits b g (trim w) := by
  have t (a i) (h : badgeFits a i) : within (min 4 a) i := by
    unfold badgeFits at h
    unfold within
    omega
  refine ⟨d.reach.1,d.k,?_,?_,?_,d.tx,d.ty,d.tz,t _ _ d.capX,t _ _ d.capY,t _ _ d.capZ,?_⟩
  · rw [d.x];rfl
  · rw [d.y];rfl
  · exact min_le_min le_rfl d.z
  have := d.size
  simp only [trim];omega

theorem deferral (g : H → Status) (m : Mask) {f : Bits 4} {l : Labeling m H}
    (x : Choices g u b f (role l)) :
    (∏ j,basePrice (picked x j) false) =
      (∏ j,basePrice (picked x j) (mark4 (picked x) j)) * discount m := by
  have d (a : H → Choice) (j : H) :
      basePrice (a j) false = basePrice (a j) (mark4 a j) * (if four a j then 4 else 1) := by
    by_cases e : four a j
    · have h := e.1
      have dd : (a j).shape≠.dark := by
        generalize a j=q at h ⊢
        cases q with
        | plain r => exact (plainSmall r h).elim
        | muted i o b => simp [Choice.shape]
      simp [basePrice,mark4,e,dd,prepaid,h]
    simp [mark4,e]
  simp_rw [d (picked x)]
  rw [prod_mul_distrib]
  refine congrArg (_ * ·) ?_
  rw [←prod_filter]
  unfold discount
  split
  · rename_i h
    obtain ⟨a,t⟩ := existsFour (picked x) ((actualFour x).mpr h)
    have eq : univ.filter (four (picked x))={a} := by
      ext j
      rw [mem_filter,mem_singleton]
      exact ⟨fun y => onlyFour x j a y.2 t,fun e => e.symm ▸ ⟨mem_univ _,t⟩⟩
    rw [eq,prod_singleton]
  rename_i h
  have eq : univ.filter (four (picked x))=∅ := eq_empty_iff_forall_notMem.mpr
    (fun j y => h ((actualFour x).mp ⟨j,(mem_filter.mp y).2.1⟩))
  rw [eq,prod_empty]
#print axioms deferral
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest

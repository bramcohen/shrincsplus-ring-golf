import Uniform2754ChainPrefixProofMixed
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed
variable {b u : ℕ} {g : Fin n → Status} {w : Window}

def normTag (x t : ℕ) := if x = 0 then 0 else t

def restrictWindow (w : Window) : Window := { trim w with
    tx := normTag w.x w.tx, ty := normTag w.y w.ty, tz := normTag w.z w.tz }

theorem Tracks.small (d : Tracks b g w) : Fits b g (restrictWindow w) := by
  have t (a i : ℕ) (h : i ≤ 2) : within (min 4 a) (normTag a i) := by
    unfold within normTag
    split <;> omega
  have e (a x i) (h : (atAge b g a).card ≤ x) (cov : coveredBy b g a i) :
      coveredBy b g a (normTag x i) := by
    intro j hj
    have c : 0 < (atAge b g a).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    rw [normTag,if_neg (by omega)]
    exact cov j hj
  refine ⟨d.reach.1,d.k,?_,?_,?_,e _ _ _ d.x.le d.tx,e _ _ _ d.y.le d.ty,e _ _ _ d.z d.tz,
    t _ _ d.capX,t _ _ d.capY,t _ _ d.capZ,?_⟩
  · rw [d.x];rfl
  · rw [d.y];rfl
  · exact min_le_min le_rfl d.z
  have := d.size
  simp only [restrictWindow,trim];omega

#print axioms Tracks.small
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

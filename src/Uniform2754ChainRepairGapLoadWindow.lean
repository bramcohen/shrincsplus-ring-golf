import Uniform2754ChainRepairGapLoadProfile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

structure FitsSummary (n : ℕ) (w : Window) (d : Summary) : Prop where
  k : d.pop 0=w.k
  x : d.pop 1=w.x
  y : d.pop 2=w.y
  z : d.pop 3 ≤ w.z
  all : ∑ a∈range 5,d.pop a=n
  le : ∀ a,d.badges a ≤ d.pop a
  maxStar : ∀ a,a < 4 → d.badges a ≤ 1
  tx : w.tx=0 → d.badges 1=0
  ty : w.ty=0 → d.badges 2=0
  tz : w.tz=0 → d.badges 3=0
  capX : badgeFits w.x w.tx
  capY : badgeFits w.y w.ty
  capZ : badgeFits w.z w.tz
  size : w.k+w.x+w.y+w.z ≤ n
  stop : ∀ a,5 ≤ a → d.pop a=0

theorem countLabels (b : ℕ) (g : Fin n → Status) :
    ∑ a∈range 5,(atAge b g a).card=n := by
  have p := sum_fiberwise_of_maps_to (fun j _ => ageBound j g b :
    ∀ j∈univ, ageAt b (g j)∈range 5) (fun _ => (1:ℕ))
  simpa [atAge] using p

theorem FitsSummary.ofDesc (d : Describes b g w) : FitsSummary n w (summary b g) := by
  have tag (a t : ℕ) (e : coveredBy b g a t) (v : t=0) : (star b g a).card=0 := by
    subst t
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro j h
    obtain ⟨m,u⟩ := mem_filter.mp h
    have l := e j (mem_filter.mp m).2
    rw [u] at l
    exact (by decide : ¬ 4 ≤ budget 0) l
  refine ⟨d.k,d.x,d.y,d.z,countLabels b g,fun a => card_le_card (filter_subset (fun j => badge (g j)=4) (ageCohort b g a)),
    fun a h => oneStar d.reach.1 a h,tag 1 _ d.tx,tag 2 _ d.ty,tag 3 _ d.tz,
    d.capX,d.capY,d.capZ,by simpa only [Fintype.card_fin] using d.size,?_⟩
  intro a ha
  change (atAge b g a).card=0
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro j h
  have e := mem_range.mp (ageBound j g b)
  rw [(mem_filter.mp h).2] at e
  omega
#print axioms FitsSummary.ofDesc
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest

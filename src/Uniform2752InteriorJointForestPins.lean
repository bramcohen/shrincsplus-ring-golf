import Uniform2752InteriorJointFar
import Uniform2752InteriorJointPinned
import Uniform2752InteriorBandLatePaid

/-! JointForestPins2752. The guard substitution preserves the late marker witnesses. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.GuardMask Contacts.Cover PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
variable {k : Fin 3} {q : ℕ} {J : Type}

theorem sitePut (k : Fin 3) (x : Ticket) (t : Column) (j : ℕ) (hj : j ≤ 44) :
    (Event.path k (putCol k x t)).site j = (Event.path k x).site j := by
  rw [← drawSite k _ j hj,← drawSite k x j hj]
  simp [putCol]

theorem turnPut (k : Fin 3) (x : Ticket) (t : Column) (j : ℕ) (hj : j < 44) :
    Event.turn (putCol k x t) j = Event.turn x j := by
  rw [← sameDir k _ j hj,← sameDir k x j hj]
  simp [putCol]

theorem outerPut (k : Fin 3) (x : Ticket) (b : Column) (t : ℕ) (ht : t < 44) :
    outer (Event.path k (putCol k x b)) t = outer (Event.path k x) t := by
  have d : (Event.path k (putCol k x b)).dir t = (Event.path k x).dir t :=
    turnPut k x b t ht
  unfold outer Sibling
  rw [d,sitePut k x b t ht.le]

theorem sitesPut (k : Fin 3) (f : J ↪ Fin q) (a : Bucket q) (r : Ticket)
    (tag : Pins J) (l : Fin q) (j : ℕ) (hj : j ≤ 44) :
    (Event.tapes k (putCols k f (a,r) tag).1).pos l j = (Event.tapes k a).pos l j := by
  change (Event.path k ((putCols k f (a,r) tag).1 l)).site j = (Event.path k (a l)).site j
  simp only [putCols]
  split
  · exact sitePut _ _ _ _ hj
  · rfl

def Guarded (k : Fin 3) (f : J ↪ Fin q) (a : Bucket q) (r : Ticket) : Prop :=
  ∀ i, Support ((endPos k (a (f i))).val - ((endPos k r).val : ℤ))

theorem guardedPut (k : Fin 3) (f : J ↪ Fin q) (a : Bucket q) (r : Ticket)
    (tag : Pins J) :
    Guarded k f (putCols k f (a,r) tag).1 (putCols k f (a,r) tag).2 ↔ Guarded k f a r := by
  unfold Guarded
  apply forall_congr'
  intro i
  have s : endPos k ((putCols k f (a,r) tag).1 (f i)) = endPos k (a (f i)) :=
    sitesPut k f a r tag _ 44 le_rfl
  have e : endPos k (putCols k f (a,r) tag).2 = endPos k r := sitePut k r tag.2 44 le_rfl
  rw [s,e]

theorem fixedGuarded (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (t : Columns (finalState u).2.2.1.val z.2)
    (f : RosterFor q u z.2) (a : Bucket q) (r : Ticket)
    (nz : fixedDraw S c u z t f a r ≠ 0) : Guarded k f a r := by
  obtain ⟨x,hx,term⟩ := exists_ne_zero_of_sum_ne_zero nz
  have mass : S.family.mass x a r ≠ 0 :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
  have recF : Records f (centersAt k a r 44).toList x.guardPerm.toList := by
    by_contra no
    exact term (if_neg no)
  rintro (i|i)
  · have onList : f (.inl i) ∈ (centersAt k a r 44).toList := by
      rw [← recF.1]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    have eq : (endPos k (a (f (.inl i)))).val = (endPos k r).val :=
      (mem_filter.mp (mem_toList.mp onList)).2
    rw [eq]
    exact ⟨0,Or.inl rfl,by simp [Geometry.same]⟩
  · have onList : f (.inr i) ∈ x.guardPerm.toList := by
      rw [← recF.2]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨g,paid⟩ := Source.paidOrder mass
    have active := activeMask (guardGrowth _ _ g _ paid) _ onList
    have aff : Affects (Event.terminal k (a (f (.inr i)))) (Event.terminal k r) := by
      by_contra no
      exact active ((mask_eq_zero_iff _ _).mpr no)
    exact touchSupport (affectsTouch aff)

theorem forcedGuarded (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (t : Columns (finalState u).2.2.1.val z.2)
    (f : RosterFor q u z.2) (a : Bucket q) (r : Ticket)
    (nz : forcedDraw S c u z t f a r ≠ 0) : Guarded k f a r := by
  let tag : Pins (Fin (finalState u).2.2.1.val ⊕ Fin z.2.1.val) :=
    (Sum.elim t.2.1 t.2.2,t.1)
  exact (guardedPut k f a r tag).mp (fixedGuarded S c u z t f _ _ nz)

def forestSeen (p : Tapes (Fin q)) (w : Path) (t : ℕ) (A : EndTree.Term) : Prop :=
  ∀ m ∈ A, ∃ l, (FrameOf.mk (outer w t) false).marker p (t+2) m.1 m.2 l

theorem forestPins (k : Fin 3) (f : J ↪ Fin q) (a : Bucket q) (r : Ticket)
    (tag : Pins J) (ok : Guarded k f a r) (t : ℕ) (lo : 36 ≤ t) (hi : t < 44)
    {A : EndTree.Term} (inF : A ∈ EndTree.forest (44-t) (1-(Event.turn r 43).toNat)) :
    let y := putCols k f (a,r) tag
    forestSeen (Event.tapes k y.1) (Event.path k y.2) t A ↔
      forestSeen (Event.tapes k a) (Event.path k r) t A := by
  intro y
  have side : (Event.path k y.2).dir 43 = Event.turn r 43 := turnPut k r tag.2 43 (by decide)
  have root : outer (Event.path k y.2) t = outer (Event.path k r) t := outerPut k r tag.2 t hi
  have ok' : Guarded k f y.1 y.2 := (guardedPut k f a r tag).mpr ok
  unfold forestSeen
  refine forall_congr' fun m => forall_congr' fun hm => exists_congr fun l => ?_
  have age := BandSites.Layout.forest_age inF hm
  by_cases early : t+2+m.1 ≤ 44
  · have eq : (Event.tapes k y.1).pos l (t+2+m.1) = (Event.tapes k a).pos l (t+2+m.1) :=
      sitesPut k f a r tag l _ early
    unfold FrameOf.marker
    rw [eq,root]
  have day : t+2+m.1 = 45 := by omega
  by_cases sel : ∃ i, f i = l
  · obtain ⟨i,rfl⟩ := sel
    have inF' : A ∈ EndTree.forest (44-t) (1-((Event.path k y.2).dir 43).toNat) := by
      rw [side]
      exact inF
    constructor
    · intro hit
      exact (forestAway (Event.tapes k y.1) (Event.path k y.2) t lo hi inF' hm _ day hit
        (forbiddenSupport (ok' i))).elim
    · intro hit
      exact (forestAway (Event.tapes k a) (Event.path k r) t lo hi inF hm _ day hit
        (forbiddenSupport (ok i))).elim
  · have same : y.1 l = a l := by simp [y,putCols,sel]
    unfold FrameOf.marker
    rw [root]
    simp only [Event.tapes,same]

#print axioms sitePut
#print axioms turnPut
#print axioms outerPut
#print axioms sitesPut
#print axioms guardedPut
#print axioms fixedGuarded
#print axioms forcedGuarded
#print axioms forestPins
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

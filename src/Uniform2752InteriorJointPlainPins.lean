import Uniform2752InteriorJointForestPins
import Uniform2752InteriorJointRoster

/-! JointPlainPins2752. Move prices, keeping all recipe choices on the changed draw. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover Contacts.Sieve.Large PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000
variable {q : ℕ} {J : Type}

theorem digitsPut (k : Fin 3) (r : Ticket) (b : Column) :
    Event.digits (putCol k r b) = Event.digits r := by
  change Paths.ordinary (draw k (putCol k r b)).2.1 = Paths.ordinary (draw k r).2.1
  simp [putCol]

section
variable (k : Fin 3) (f : J ↪ Fin q) (a : Bucket q) (r : Ticket) (tag : Pins J)
local notation "Y" => putCols k f (a,r) tag

theorem markerPins (F : FrameOf) (s i : ℕ) (x : ℤ) (day : s+i ≤ 44) (l : Fin q) :
    F.marker (Event.tapes k Y.1) s i x l ↔ F.marker (Event.tapes k a) s i x l := by
  unfold FrameOf.marker
  rw [sitesPut k f a r tag l _ day]

theorem smallPins (d : Recipe k q) : firstBill d Y.1 = firstBill d a := by
  have occ : Sieve.Small.occupied d.firstFrame (Event.tapes k Y.1) (d.raw.date.val+1) =
      Sieve.Small.occupied d.firstFrame (Event.tapes k a) (d.raw.date.val+1) := by
    ext x
    simp only [Sieve.Small.occupied,mem_filter,mem_univ,true_and]
    exact exists_congr fun l => markerPins k f a r tag _ _ _ _ (by
      have := d.raw.date.isLt
      have := x.1.isLt
      omega) l
  unfold firstBill
  rw [occ]

theorem gridPins (F : FrameOf) (t : ℕ) (early : t < 36) :
    Sieve.Later.Grid.occupied F (Event.tapes k Y.1) t =
      Sieve.Later.Grid.occupied F (Event.tapes k a) t := by
  ext x
  simp only [Sieve.Later.Grid.occupied,Sieve.Later.Grid.present,mem_filter]
  have h := markerPins k f a r tag F (t+2) x.1.val x.2.val (by have := x.1.isLt; omega)
  simp only [h]

theorem visitsPins (t : ℕ) (ht : t ≤ 44) (x : Site) :
    Visited (Event.tapes k Y.1) t x ↔ Visited (Event.tapes k a) t x := by
  exact exists_congr fun l => by rw [sitesPut k f a r tag l t ht]

theorem unresPins (t : ℕ) (ht : t < 44) :
    Unres (Event.tapes k Y.1) (Event.path k Y.2) (Event.digits ∘ Y.1) (Event.digits Y.2) t ↔
      Unres (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t := by
  refine not_congr (exists_congr fun l => ?_)
  have hd : (Event.tapes k Y.1).dir l t = (Event.tapes k a).dir l t := by
    change Event.turn (Y.1 l) t = Event.turn (a l) t
    simp only [putCols]
    split
    · exact turnPut _ _ _ _ ht
    · rfl
  have rank : Event.digits (Y.1 l) = Event.digits (a l) := by
    simp only [putCols]
    split
    · exact digitsPut _ _ _
    · rfl
  have td : (Event.path k Y.2).dir t = (Event.path k r).dir t := turnPut k r tag.2 t ht
  have ts : (Event.path k Y.2).site t = (Event.path k r).site t := sitePut k r tag.2 t ht.le
  have tr : Event.digits Y.2 = Event.digits r := digitsPut k r tag.2
  unfold Resolves
  rw [sitesPut k f a r tag l t ht.le,ts,hd,td,tr,Function.comp_apply,rank]
  rfl

theorem latePins (ok : Guarded k f a r) (S : SlotData) (t : ℕ) (lo : 36 ≤ t) (hi : t < 44)
    (frame : S.frame = ⟨outer (Event.path k r) t,false⟩)
    (side : S.side = 1-(Event.turn r 43).toNat) :
    ((EndTree.forest (44-t) S.side).filter (seenTree (Event.tapes k Y.1) S t)) =
      ((EndTree.forest (44-t) S.side).filter (seenTree (Event.tapes k a) S t)) := by
  apply filter_congr
  intro A hA
  rw [side] at hA
  have root : outer (Event.path k Y.2) t = outer (Event.path k r) t := outerPut k r tag.2 t hi
  simpa only [forestSeen,seenTree,frame,root] using forestPins k f a r tag ok t lo hi hA

theorem slotPins (ok : Guarded k f a r) (S : SlotData) (t : ℕ) (hi : t < 44)
    (frame : S.frame = ⟨outer (Event.path k r) t,false⟩)
    (side : S.side = 1-(Event.turn r 43).toNat) :
    slotBill (Event.tapes k Y.1) (Event.path k Y.2) (Event.digits ∘ Y.1) (Event.digits Y.2) S t =
      slotBill (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) S t := by
  have td : (Event.path k Y.2).dir t = (Event.path k r).dir t := turnPut k r tag.2 t hi
  have ts : (Event.path k Y.2).site t = (Event.path k r).site t := sitePut k r tag.2 t hi.le
  have vd := visitsPins k f a r tag t hi.le
  have vo := visitsPins k f a r tag (t+1) hi
  have ur := unresPins k f a r tag t hi
  simp only [slotBill,slotMass,gridBill,forestBill,liveSlot,siteD,siteO,Sibling,td,ts,vd,vo,ur]
  by_cases early : t < 36
  · simp only [gridPins k f a r tag S.frame t early,not_le.mpr early,and_false,↓reduceIte]
  · simp only [early,and_false,↓reduceIte,latePins k f a r tag ok S t (by omega) hi frame side]

theorem plainPins (ok : Guarded k f a r) (d : Recipe k q)
    (frames : ∀ i, (d.slot i).frame = ⟨outer (Event.path k r) i.val,false⟩)
    (sides : ∀ i, (d.slot i).side = 1-(Event.turn r 43).toNat) :
    plainBill d Y.1 Y.2 = plainBill d a r := by
  unfold plainBill
  rw [smallPins k f a r tag]
  exact congrArg (_ * ·) (prod_congr rfl fun i _ =>
    slotPins k f a r tag ok (d.slot i) i.val i.isLt (frames i) (sides i))

end
theorem forcedPlain {k : Fin 3} (lo : 4 ≤ q) (hi : q ≤ 28) (menu : Finset Arc → ℕ)
    (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
    (t : Columns (finalState u).2.2.1.val z.2) (f : RosterFor q u z.2)
    (a : Bucket q) (r : Ticket)
    (nz : forcedDraw (fromTickets k q lo hi menu) c u z t f a r ≠ 0) :
    let y := putCols k f (a,r) (Sum.elim t.2.1 t.2.2,t.1)
    forcedDraw (fromTickets k q lo hi menu) c u z t f a r =
      plainBill ((fromTickets k q lo hi menu).get y.1 y.2) a r := by
  intro y
  let S := fromTickets k q lo hi menu
  have ok := forcedGuarded S c u z t f a r nz
  change fixedDraw S c u z t f y.1 y.2 = _
  change fixedDraw S c u z t f y.1 y.2 ≠ 0 at nz
  rw [fixedProjected,rosterBill] at nz ⊢
  split at nz
  · rename_i h
    rw [if_pos h]
    apply plainPins k f a r (Sum.elim t.2.1 t.2.2,t.1) ok (S.get y.1 y.2)
    · intro i
      change FrameOf.mk (outer (Event.path k y.2) i.val) ((placement k y.1 y.2).reverse i) = _
      have root : outer (Event.path k y.2) i.val = outer (Event.path k r) i.val :=
        outerPut k r t.1 i.val i.isLt
      rw [placementForward,root]
    · intro i
      change 1-(Event.turn (putCol k r t.1) 43).toNat = _
      rw [turnPut _ _ _ _ (by decide)]
  · exact (nz rfl).elim

#print axioms digitsPut
#print axioms markerPins
#print axioms smallPins
#print axioms gridPins
#print axioms visitsPins
#print axioms unresPins
#print axioms latePins
#print axioms slotPins
#print axioms plainPins
#print axioms forcedPlain
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

import Uniform2752LargeFirstPlanQuote

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh

theorem swap_average {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (flip : X × Y → X × Y) (inv : Function.Involutive flip) (f : X → ℚ) :
    avg f = avg (fun x => avg (fun y => f (flip (x,y)).1)) := by
  have eq := Equiv.sum_comp (inv.toPerm) (fun z => f z.1)
  change (∑ z : X × Y, f (flip z).1) = ∑ z : X × Y, f z.1 at eq
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  unfold avg
  rw [← sum_div,eq]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]

open Contacts PhysicalRanks Paths
open _root_.Alias29.Digest (Ticket)

def changeColumn (k : Fin 3) (r : Ticket) (c : Column) :=
  (draw k).symm ((draw k r).1,(draw k r).2.1,c,(draw k r).2.2.2)

theorem draw_change (k : Fin 3) (r : Ticket) (c : Column) :
    draw k (changeColumn k r c) = ((draw k r).1,(draw k r).2.1,c,(draw k r).2.2.2) :=
  (draw k).apply_symm_apply _

theorem target_average (k : Fin 3) (f : Ticket → ℚ) :
    avg f = avg (fun r => avg (fun c => f (changeColumn k r c))) := by
  exact swap_average (fun z : Ticket × Column => (changeColumn k z.1 z.2,(draw k z.1).2.2.1))
    (by
      rintro ⟨r,c⟩
      dsimp only
      rw [draw_change]
      apply Prod.ext
      · apply (draw k).injective
        rw [draw_change,draw_change]
      · rfl) f

theorem target_end (k : Fin 3) (r : Ticket) (c : Column) :
    Event.terminal k (changeColumn k r c) = realize ((Event.path k r).site 44) c := by
  rw [← sameEnd k,draw_change,drawSite k r 44 le_rfl]

theorem target_owner (k : Fin 3) (r : Ticket) (c : Column) :
    Event.owner k (changeColumn k r c) = Event.owner k r :=
  congrArg (fun y => y.1.1) (draw_change k r c)

theorem target_pos (k : Fin 3) (r : Ticket) (c : Column) (i : ℕ) (hi : i ≤ 44) :
    (Event.path k (changeColumn k r c)).site i = (Event.path k r).site i := by
  rw [← drawSite k _ i hi,draw_change,drawSite k r i hi]

theorem target_dir (k : Fin 3) (r : Ticket) (c : Column) (i : ℕ) (hi : i < 44) :
    (Event.path k (changeColumn k r c)).dir i = (Event.path k r).dir i := by
  change Event.turn (changeColumn k r c) i = Event.turn r i
  rw [← sameDir k _ i hi,draw_change,sameDir k r i hi]

end Refresh
namespace Refresh
open Contacts Donor
open Uniform2752InteriorBandTariff

structure SameTarget (w w' : Path) : Prop where
  site : ∀ s, s ≤ 44 → w.site s = w'.site s
  dir : ∀ s, s < 44 → w.dir s = w'.dir s

variable {w w' : Path}

theorem SameTarget.menu_eq (h : SameTarget w w') (s j : ℕ) (T : Terms) :
    menu w j s T = menu w' j s T := by
  unfold menu complete
  rw [h.dir 43 (by decide)]

theorem SameTarget.plans_eq (h : SameTarget w w') (D : Finset ℕ) (j : ℕ) (T : ℕ → Terms) :
    plans w D j T = plans w' D j T := by
  unfold plans
  have eq : (fun s : D => menu w j s.val (T s.val)) =
      (fun s : D => menu w' j s.val (T s.val)) := funext fun _ => h.menu_eq _ _ _
  rw [eq]

theorem SameTarget.pick_eq (h : SameTarget w w') (s : ℕ) (hs : s < 44) (m : Pick) :
    pickSites w s m = pickSites w' s m := by
  have tip : tipKey w s = tipKey w' s := by
    funext u
    unfold tipKey markerSite outerChild
    rw [h.site s hs.le,h.dir s hs]
  rcases m with b|a|a
  · cases b <;> simp only [pickSites,siteD,siteO,h.site s hs.le,h.dir s hs]
  · simp only [pickSites,tip]
  simp only [pickSites,tip]

theorem SameTarget.footprint_eq (h : SameTarget w w') {D : Finset ℕ}
    (bounds : ∀ s ∈ D, s < 44) (m : D → Pick) :
    footprint w D m = footprint w' D m := by
  exact biUnion_congr rfl fun s _ => h.pick_eq _ (bounds s.val s.property) _

end Refresh
namespace Refresh
open Contacts Paths Batch Ordering
variable {w w' : Path} {q : ℕ}

theorem SameTarget.counts_eq (h : SameTarget w w') (p : Tapes (Fin q)) (t : Timeline) :
    tapeCounts p w t = tapeCounts p w' t := by
  apply propext
  apply forall_congr'
  intro z
  have same (i : ℕ) (hi : i ≤ 4) : sameSite p w z i = sameSite p w' z i := by
    unfold sameSite
    rw [h.site _ (by omega)]
  have hs : freshSet (sameSite p w z) = freshSet (sameSite p w' z) := by
    unfold freshSet
    apply biUnion_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [same (i+1) (by omega),same i (by omega)]
  rw [same 0 (by decide),same 4 le_rfl,hs]

theorem SameTarget.rate_eq (h : SameTarget w w') (p : Tapes (Fin q)) (M : Fin 11 → Miss) :
    maskRate p w M = maskRate p w' M := by
  have eq (v : Pool (Option (Fin q)) Ranks) : tapeMask p w v = tapeMask p w' v := by
    funext z
    unfold tapeMask
    have pos (i : Fin 4) : w.site (4*z.val+i.val) = w'.site (4*z.val+i.val) :=
      h.site _ (by omega)
    have dir (i : Fin 4) : w.dir (4*z.val+i.val) = w'.dir (4*z.val+i.val) :=
      h.dir _ (by omega)
    simp only [pos,dir]
  unfold maskRate
  simp only [eq]

end Refresh
namespace Refresh
open Contacts PhysicalRanks Paths Batch
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem same_target (k : Fin 3) (r : Ticket) (c : Column) :
    SameTarget (Event.path k (changeColumn k r c)) (Event.path k r) :=
  ⟨target_pos k r c,target_dir k r c⟩

theorem target_selected (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (p : Tapes (Fin q))
    (r : Ticket) (c : Column) (hj : j < 36) :
    selectedTapes P k j b p (changeColumn k r c) = selectedTapes P k j b p r := by
  have eq : firstFrame k (changeColumn k r c) j = firstFrame k r j := by
    unfold firstFrame Sibling
    rw [target_pos k r c j (by omega),target_dir k r c j (by omega)]
  unfold selectedTapes
  rw [eq]

theorem target_weight (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (c : Column) (M : Fin 11 → Miss) (S : Finset (Fin q))
    (x : Fin q → Fin (Event.width k)) (p : Tapes (Fin q)) (hj : j < 36) :
    frontWeight P k j b t (changeColumn k r c) M S x p =
      frontWeight P k j b t r M S x p := by
  have h := same_target k r c
  unfold frontWeight
  rw [target_owner,h.counts_eq,h.rate_eq,target_selected P k j b p r c hj]

end Refresh
#print axioms Refresh.target_average
#print axioms Refresh.target_end
#print axioms Refresh.SameTarget.footprint_eq
#print axioms Refresh.target_weight
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover

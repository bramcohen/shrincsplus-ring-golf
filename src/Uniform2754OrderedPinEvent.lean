import Uniform2754OrderedPinAgreement
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews.Pins
open Contacts Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

open Partial Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
variable {n : ℕ}

def assigned (u : Core 0) (z : Fin n → Site) (v : Fin n → Core 0) (c : Fin n → Copy) :=
  fun j => path u.1 ((z j,bitsOf (v j)),c j)

theorem final (y : Ticket) (z : Fin n → Site) (b : Bucket n) (c : Fin n → Copy)
    (h : suffix36 0 y (traces z b)) :
    finalEight (routeOf 0 (draw 0 y).1)
      (assigned (draw 0 y).1 z (drawAll 0 (Fin n) b).1 c)
      ((drawAll 0 (Fin n) b).2.1,(draw 0 y).2.1)
      (draw 0 y).2.2.1 (drawAll 0 (Fin n) b).2.2.2 := by
  let p := assigned (draw 0 y).1 z (drawAll 0 (Fin n) b).1 c
  have dirs : ∀ j, read (p j) 36 8 = bitsOf (draw 0 (b j)).1 := fun j =>
    tail (draw 0 y).1.1 ((z j,bitsOf (draw 0 (b j)).1),c j)
  have start : ∀ j, (p j).site 36 = z j := fun j =>
    pinned (draw 0 y).1.1 ((z j,bitsOf (draw 0 (b j)).1),c j)
  unfold finalEight
  dsimp only
  rw [restore,sameEnd]
  constructor
  · intro i
    let t := 36+i.val
    have lo : 36 ≤ t := by unfold t;omega
    have hi : t < 44 := by unfold t;omega
    rcases h.2 ⟨t,hi⟩ lo with e | ⟨j,e,r⟩
    · exact Or.inl (joins b p dirs z start (45-t) (t+1) _ (by omega) (by omega) e)
    right
    right
    refine ⟨j,?_,?_⟩
    · change step ((full b p j).site t) (!(full b p j).dir t) = Sibling (Event.path 0 y) t
      rw [full_site b p dirs z start _ _ lo (by omega),full_dir b p dirs _ _ lo (by omega)]
      change step _ (!(if 36 ≤ t%46 then Event.turn (b j) (t%46) else false)) = _ at e
      rw [Nat.mod_eq_of_lt (by omega),if_pos lo] at e
      exact e
    change Event.digits y t ≤ if 36 ≤ t then Event.digits (b j) t else 0 at r
    rw [if_pos lo] at r
    exact r
  have ends : (fun j => realize ((p j).site 44) (draw 0 (b j)).2.2.1) =
      end36 (traces z b) := by
    funext j
    have e := full_site b p dirs z start j 44 (by decide) (by decide)
    unfold full at e
    rw [unchangedSite _ _ le_rfl] at e
    rw [e]
    rfl
  have guard := h.1
  rw [← ends] at guard
  exact guard

#print axioms final

import Uniform2752LargeFirstRequests
import Uniform2752LargeSweepTips

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Donor
variable {q : ℕ}

def occupied (p : Tapes (Fin q)) (t x : ℕ) := ∃ l, (p.pos l t).val = x

def outer (w : Path) (s : ℕ) := step (Sibling w s) (!(w.dir s))

theorem outer_val (w : Path) (s : ℕ) : (outer w s).val = outerChild w s := by
  change (2*((2*(w.site s).val + (!w.dir s).toNat)%2049) + (!w.dir s).toNat)%2049 = _
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod,outerChild]
  cases w.dir s <;> simp <;> omega

theorem other_O (w : Path) (s : ℕ) :
    ((Sibling w s).val+1024+(!w.dir s).toNat)%2049 = siteO w s := by
  change (((2*(w.site s).val + (!w.dir s).toNat)%2049)+1024+(!w.dir s).toNat)%2049 = _
  rw [add_assoc _ 1024,Nat.mod_add_mod,siteO]
  congr 1
  omega

theorem prior_miss {p : Tapes (Fin q)} {w : Path} {s : ℕ}
    (center : ∀ l, p.pos l s = w.site s → p.dir l s = w.dir s)
    (noD : ¬ occupied p s (siteD w s)) :
    ¬ Visited p (s+1) (Sibling w s) := by
  rintro ⟨l,e⟩
  rw [p.follows] at e
  by_cases h : p.pos l s = w.site s
  · rw [center l h,h] at e
    exact stepDiff _ _ e
  exact noD ⟨l,other_parent h e⟩

theorem outer_absent {p : Tapes (Fin q)} {w : Path} {s : ℕ}
    (miss : ¬ Visited p (s+1) (Sibling w s))
    (noO : ¬ occupied p (s+1) (siteO w s)) (l : Fin q) (b : Bool) :
    step (p.pos l (s+1)) b ≠ outer w s := by
  intro h
  have eq := other_parent (fun e => miss ⟨l,e⟩) h
  exact noO ⟨l,eq.trans (other_O w s)⟩

theorem request_cover {p : Tapes (Fin q)} {w : Path} {j s : ℕ}
    (live : s < 44) (diff : s ≠ j) (need : request p w j s)
    (center : ∀ l, p.pos l s = w.site s → p.dir l s = w.dir s) :
    occupied p s (siteD w s) ∨ occupied p (s+1) (siteO w s) ∨
      (j < s ∧ Joined p (44-s) (s+2) (outer w s) ∧ ¬Visited p (s+2) (outer w s)) := by
  by_cases d : occupied p s (siteD w s)
  · exact Or.inl d
  by_cases o : occupied p (s+1) (siteO w s)
  · exact Or.inr (Or.inl o)
  have no : ¬ offCenter p w s := by
    rintro ⟨l,h,b,e⟩
    exact d ⟨l,other_parent h e⟩
  have absent := outer_absent (prior_miss center d) o
  unfold request at need
  by_cases h : s < j
  · rw [if_pos h] at need
    obtain ⟨l,eq|eq⟩ := need.resolve_left no (!(w.dir s))
    · exact (absent l false eq.symm).elim
    · exact (absent l true eq.symm).elim
  rw [if_neg h,if_neg diff] at need
  have joined := need.resolve_left no
  rw [show 45-s = (44-s)+1 by omega] at joined
  change ∀ b, Joined p (44-s) (s+2) (step (Sibling w s) b) ∨ Sent p (s+1) (step (Sibling w s) b) at joined
  refine Or.inr (Or.inr ⟨by omega,?_,?_⟩)
  · rcases joined (!(w.dir s)) with ok|⟨l,e⟩
    · exact ok
    exact (absent l _ e).elim
  · rintro ⟨l,e⟩
    rw [p.follows] at e
    exact absent l _ e

end Refresh

namespace Refresh
open Contacts Donor
variable {q : ℕ}

/-- Only earlier roots can ask for a full cover. The last root
requires one retained marker, even when the other endpoint is occupied. -/
def charge (p : Tapes (Fin q)) (w : Path) (j s : ℕ) : Prop :=
  occupied p s (siteD w s) ∨ occupied p (s+1) (siteO w s) ∨
    (j < s ∧ if s = 43 then
      ∃ x, retainedTip (w.dir 43) 0 x ∧ occupied p 45 (markerSite w 43 0 x)
    else Joined p (44-s) (s+2) (outer w s) ∧ ¬Visited p (s+2) (outer w s))

theorem charge_of_request {p : Tapes (Fin q)} {w : Path} {j s : ℕ}
    (live : s < 44) (diff : s ≠ j) (need : request p w j s)
    (center : ∀ l, p.pos l s = w.site s → p.dir l s = w.dir s) :
    charge p w j s := by
  rcases request_cover live diff need center with d|o|⟨lt,h,v⟩
  · exact Or.inl d
  · exact Or.inr (Or.inl o)
  refine Or.inr (Or.inr ⟨lt,?_⟩)
  split
  · next hs =>
      subst s
      exact last_marker p w _ (outer_val w 43) h v
  exact ⟨h,v⟩

end Refresh

namespace Refresh
open Contacts Paths Batch Ordering
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem projected_follow (k : Fin 3) (a : Bucket q) (r : Ticket)
    (v : Slice (Group (participants k a r)) Ranks) (z : Fin 11)
    (i : Fin 4) (miss : i ∈ projected k a r v z) :
    ∀ l, (Event.tapes k a).pos l (4*z.val+i.val) = (Event.path k r).site (4*z.val+i.val) →
      (Event.tapes k a).dir l (4*z.val+i.val) = (Event.path k r).dir (4*z.val+i.val) := by
  intro l center
  have mem : l ∈ participants k a r z :=
    contains (SweepMatrix.active k a r z) (show i.val ≤ 4 by omega)
      (mem_filter.mpr ⟨mem_univ _,center⟩)
  rw [projected,Rank.unresolved] at miss
  by_contra h
  exact miss ⟨⟨l,mem⟩,center,Or.inl h⟩

end Refresh

namespace Refresh
open Contacts Paths Batch Ordering
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem projected_charge {k : Fin 3} {a : Bucket q} {r : Ticket}
    {j : ℕ} {t : Timeline} {v : Slice (Group (participants k a r)) Ranks}
    (h : tests k j t a r (projected k a r v)) (z : Fin 11) (i : Fin 4)
    (miss : i ∈ projected k a r v z) (diff : 4*z.val+i.val ≠ j) :
    charge (Event.tapes k a) (Event.path k r) j (4*z.val+i.val) :=
  charge_of_request (by omega) diff ((h.2 z).2 i miss)
    (projected_follow k a r v z i miss)

end Refresh

#print axioms Refresh.request_cover
#print axioms Refresh.charge_of_request
#print axioms Refresh.projected_follow
#print axioms Refresh.projected_charge
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover

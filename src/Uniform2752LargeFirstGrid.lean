import Uniform2752LargeFirstCharge
import Uniform2752InteriorBandOccupied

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

/-- Only the direction of each center matters here. The constant
digits witness that no center resolves the slot. -/
theorem request_valid {p : Tapes (Fin q)} {w : Path} {j s : ℕ}
    (after : j < s) (need : request p w j s)
    (center : ∀ l, p.pos l s = w.site s → p.dir l s = w.dir s)
    (noD : ¬ occupied p s (siteD w s))
    (noO : ¬ occupied p (s+1) (siteO w s)) :
    Valid p w (fun _ _ => 0) (fun _ => 1) s ∧
    Cover.Unres p w (fun _ _ => 0) (fun _ => 1) s ∧
    ¬ Visited p s (Cover.siteD w s) ∧ ¬ Visited p (s+1) (Cover.siteO w s) := by
  rw [request,if_neg (not_lt.mpr after.le),if_neg after.ne'] at need
  refine ⟨Or.inl (need.resolve_left ?_),?_,?_,?_⟩
  · rintro ⟨l,h,b,e⟩
    exact noD ⟨l,other_parent h e⟩
  · rintro ⟨l,h,n|lt⟩
    · exact n (center l h)
    exact (by decide : ¬ (1:ℕ) ≤ 0) lt
  · rintro ⟨l,e⟩
    exact noD ⟨l,congrArg Fin.val e⟩
  · rintro ⟨l,e⟩
    exact noO ⟨l,(congrArg Fin.val e).trans (other_O w s)⟩

def frame (w : Path) (s : ℕ) : FrameOf := ⟨outer w s,false⟩

theorem marker_value {p : Tapes (Fin q)} {w : Path} {s i x : ℕ} {l : Fin q}
    (h : (frame w s).marker p (s+2) i x l) :
    (p.pos l (s+2+i)).val = markerSite w s i x := by
  have eq : ((p.pos l (s+2+i)).val - (2:ℤ)^i*(outer w s).val) % 2049 =
      (1024+(x:ℤ)) % 2049 := h.2.2
  rw [outer_val] at eq
  have shift := congrArg (fun a : ℤ => (a + (2:ℤ)^i*outerChild w s) % 2049) eq
  simp only [Int.emod_add_emod,sub_add_cancel] at shift
  rw [show 1024+(x:ℤ)+2^i*outerChild w s =
      (outerChild w s:ℤ)*2^i+1024+x by ring] at shift
  have z : (p.pos l (s+2+i)).val % 2049 = markerSite w s i x := by
    unfold markerSite
    exact_mod_cast shift
  rwa [Nat.mod_eq_of_lt (p.pos l (s+2+i)).isLt] at z

end Refresh

namespace Refresh
open Contacts Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
variable {q : ℕ}

/-- The depth-eight grid witnesses may be read from positions only.
The two excluded age-seven endpoints at slot 35 stay excluded. -/
theorem grid_request {p : Tapes (Fin q)} {w : Path} {j s z u d : ℕ}
    (early : s < 36) (after : j < s) (need : request p w j s)
    (center : ∀ l, p.pos l s = w.site s → p.dir l s = w.dir s)
    (noD : ¬ occupied p s (siteD w s))
    (noO : ¬ occupied p (s+1) (siteO w s))
    (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d) :
    ∃ U : Finset Key,
      (Wave.coverage q z u d).getD s 0 ≤ (U.biUnion Later.Grid.segment).card ∧
      ∀ k ∈ U, k.2.val ≤ 2^k.1.val ∧ ¬ Later.Grid.removed s k ∧
        occupied p (s+2+k.1.val) (markerSite w s k.1.val k.2.val) := by
  obtain ⟨ok,un,nd,no⟩ := request_valid after need center noD noO
  refine ⟨Later.Grid.occupied (frame w s) p s,
    Cover.occupied_coverage p w _ _ s early ok un nd no (frame w s) rfl vz book,?_⟩
  intro k hk
  obtain ⟨⟨small,l,here⟩,keep⟩ := (mem_filter.mp hk).2
  exact ⟨small,keep,l,marker_value here⟩

end Refresh

#print axioms Refresh.request_valid
#print axioms Refresh.marker_value
#print axioms Refresh.grid_request
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover

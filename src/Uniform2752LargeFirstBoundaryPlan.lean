import Uniform2752LargeFirstBoundaryWord
import Uniform2752LargeFirstFootprint

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace BoundaryFrame
open Contacts Donor Refresh Contacts.Sieve
open Uniform2752InteriorBandTariff

theorem shared_pick {w : Path} {j i x s : ℕ} {y : Site}
    (small : 2 * 2^i < 2049) (hx : x ≤ 2^i)
    (mark : (frame w j).atSite i y (1024+x))
    (ne : s ≠ j) {T : Terms} {m : Refresh.Pick}
    (hm : m ∈ Refresh.menu w j s T) (hv : (j+1+i,y.val) ∈ pickSites w s m) (exit : Bool) :
    x = 2^i ∧ scan (withExit w j (i+1) exit) (i+1) j = .free s := by
  suffices h : x = 2^i ∧ scan (bit w j) (i+1) j = .free s from
    ⟨h.1,free_case exit s h.2⟩
  have tip : j ≤ s → ∀ a z, z ≤ 2^a → j+1+i = s+2+a → y.val = markerSite w s a z →
      x = 2^i ∧ scan (bit w j) (i+1) j = .free s := by
    intro le a z hz date atX
    have eq : s = j+1+(s-(j+1)) := by omega
    rw [eq] at atX ⊢
    exact free_X small hx mark (by omega) hz atX
  rw [Refresh.menu] at hm
  rcases mem_insert.mp hm with rfl|hm
  · rw [pickSites,mem_singleton,Prod.mk.injEq] at hv
    have e := hv.1
    rw [← e] at hv ⊢
    exact free_D small hx mark hv.2
  rcases mem_insert.mp hm with rfl|hm
  · rw [pickSites,mem_singleton,Prod.mk.injEq] at hv
    have eq : s = j+1+(s-(j+1)) := by omega
    rw [eq] at hv ⊢
    exact free_O small hx mark (by omega) hv.2
  split at hm
  · simp at hm
  split at hm
  · obtain ⟨A,ha,rfl⟩ := mem_image.mp hm
    rw [pickSites] at hv
    obtain ⟨k,hk,e⟩ := mem_image.mp hv
    have hpool : k ∈ retainedPool s := mem_powerset.mp (mem_filter.mp ha).1 hk
    exact tip (by omega) _ _ (mem_filter.mp hpool).2.1 (congrArg Prod.fst e.symm) (congrArg Prod.snd e.symm)
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hm
  rw [pickSites] at hv
  obtain ⟨k,hk,e⟩ := mem_image.mp hv
  exact tip (by omega) _ _ (complete_inside ha hk).2.1 (congrArg Prod.fst e.symm) (congrArg Prod.snd e.symm)

end BoundaryFrame
namespace BoundaryFrame
open Contacts Contacts.Sieve.Large Contacts.Sieve.Small
open Uniform2752InteriorBandTariff

def selectedChange (w : Path) (j : ℕ) (xs : List Arc) (exit : Bool) :=
  if nearTag xs = 0 then Change.normal else
    scan (withExit w j (nearTag xs) exit) (nearTag xs) j

theorem tag_of_hit {xs : List Arc} {ys : List Marker}
    (e : Enumerated xs) (pos : ∀ a ∈ ys, inside a)
    (r : Pick xs ys) (hit : (coordX xs ys r).toNat = 2^(age xs ys r)) :
    nearTag xs = age xs ys r + 1 := by
  cases r with
  | inl a =>
    simp only [coordX,age,Int.toNat_natCast] at hit
    exact near_age e (List.get_mem xs a) hit
  | inr a =>
    simp only [coordX,age,Int.toNat_natCast] at hit
    exact ((pos _ (List.get_mem ys a)).2.ne hit).elim

theorem route_free {xs : List Arc} {ys : List Marker} {j s q : ℕ}
    {w : Path} {p : Tapes (Fin q)} {l : Fin q}
    (e : Enumerated xs) (pos : ∀ a ∈ ys, inside a) (r : Pick xs ys)
    (mark : (frame w j).marker p (j+1) (age xs ys r) (coordX xs ys r) l)
    (ne : s ≠ j) {T : Terms} {m : Refresh.Pick}
    (hm : m ∈ Refresh.menu w j s T)
    (hv : (j+1+age xs ys r,(p.pos l (j+1+age xs ys r)).val) ∈ Refresh.pickSites w s m)
    (exit : Bool) : selectedChange w j xs exit = .free s := by
  have hi : age xs ys r ≤ 8 := by cases r <;> simp only [age] <;> omega
  have pow : 2^(age xs ys r) ≤ 256 := Nat.pow_le_pow_right (by decide) hi
  obtain ⟨lo,up,atY⟩ := mark
  unfold Geometry.size at up
  have hx : (coordX xs ys r).toNat ≤ 2^(age xs ys r) := by
    exact_mod_cast (show ((coordX xs ys r).toNat : ℤ) ≤ 2^(age xs ys r) by omega)
  rw [← Int.toNat_of_nonneg lo] at atY
  obtain ⟨eq,free⟩ := shared_pick (by omega) hx atY ne hm hv exit
  rw [selectedChange,tag_of_hit e pos r eq,if_neg (Nat.succ_ne_zero _)]
  exact free

end BoundaryFrame
namespace BoundaryFrame
open Contacts Contacts.Sieve.Large Contacts.Sieve.Small
open Uniform2752InteriorBandTariff

/-- Once the free slot has been removed from the plan, no ordinary
request can use a label at its selected first marker. -/
theorem outside_footprint {xs : List Arc} {ys : List Marker} {j q : ℕ}
    {w : Path} {p : Tapes (Fin q)} {l : Fin q}
    (e : Enumerated xs) (pos : ∀ a ∈ ys, inside a) (r : Pick xs ys)
    (mark : (frame w j).marker p (j+1) (age xs ys r) (coordX xs ys r) l)
    {S : Finset ℕ} (first : j ∉ S) (exit : Bool)
    (paid : ∀ s ∈ S, selectedChange w j xs exit ≠ .free s)
    {T : ℕ → Terms} {m : S → Refresh.Pick} (ok : m ∈ Refresh.plans w S j T) :
    (j+1+age xs ys r,(p.pos l (j+1+age xs ys r)).val) ∉ Refresh.footprint w S m := by
  intro h
  obtain ⟨s,_,hit⟩ := mem_biUnion.mp h
  have ne : s.val ≠ j := by rintro eq; exact first (eq ▸ s.property)
  exact paid _ s.property (route_free e pos r mark ne (Fintype.mem_piFinset.mp ok s) hit exit)

end BoundaryFrame
#print axioms BoundaryFrame.shared_pick
#print axioms BoundaryFrame.route_free
#print axioms BoundaryFrame.outside_footprint
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover

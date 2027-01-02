import Uniform2752LargeFirstBoundaryFrame
import Uniform2752LargeSweepOrdinary
import Uniform2752LargeFirstFootprint
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
open Contacts Donor Paths Batch
namespace BoundaryFrame

def scan (s : ℕ → Bool) (d j : ℕ) : Change :=
  readWord d j (fun a => s (j+1+a.val))

theorem scan_next (s : ℕ → Bool) (d j : ℕ) :
    scan s (d+1) j = if s (j+1) then .free (j+1) else scan s d (j+1) := by
  unfold scan
  rw [readWord]
  simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
  have e : (fun a : Fin (d+1) => s (j+1+(a.val+1))) =
      (fun a : Fin (d+1) => s (j+1+1+a.val)) := by
    funext a
    exact congrArg s (by omega)
  rw [e]
  by_cases h : s (j+1) = true <;> simp [h]

theorem skip (s : ℕ → Bool) (j n d : ℕ)
    (run : ∀ a < n, s (j+1+a) = false) :
    scan s (n+d) j = scan s d (j+n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,scan_next,show s (j+1) = false from run 0 (by omega)]
    simp only [Bool.false_eq_true,if_false]
    rw [show j+n.succ = j+1+n by omega]
    apply ih
    intro a ha
    rw [show j+1+1+a = j+1+(a+1) by omega]
    exact run _ (by omega)

def bit (w : Path) (j t : ℕ) : Bool := decide (w.dir t = w.dir j)

theorem skip_run {w : Path} {j n : ℕ} (run : initialZeros w j n) (d : ℕ) :
    scan (bit w j) (n+d) j = scan (bit w j) d (j+n) := by
  apply skip
  intro a ha
  simp [bit,run a ha]

end BoundaryFrame
namespace BoundaryFrame

theorem free_of_edge {w : Path} {j i x n h u : ℕ} {y : Site}
    (small : 2 * 2^i < 2049) (hx : x ≤ 2^i)
    (mark : (frame w j).atSite i y (1024+x))
    (age : i = n+h) (hu : u ≤ 2^h)
    (arr : lands w (j+1+n) h u y)
    (hit : u = edge w j h → w.dir (j+1+n) = w.dir j) :
    x = 2^i ∧ scan (bit w j) (i+1) j = .free (j+1+n) := by
  obtain ⟨near,run,e⟩ := boundary_run small hx mark n h u age hu arr
  refine ⟨near,?_⟩
  rw [age,add_assoc,skip_run run,scan_next,show j+n+1 = j+1+n by omega]
  simp [bit,hit e]

end BoundaryFrame
namespace BoundaryFrame
open Contacts Donor

variable {w : Path} {j i x n : ℕ} {y : Site}
    (small : 2 * 2^i < 2049) (hx : x ≤ 2^i)
    (mark : (frame w j).atSite i y (1024+x))

include small hx mark

theorem free_D (atD : y.val = siteD w (j+1+i)) :
    x = 2^i ∧ scan (bit w j) (i+1) j = .free (j+1+i) := by
  refine free_of_edge (h := 0) (u := (!w.dir (j+1+i)).toNat)
    small hx mark rfl ?_ ?_ ?_
  · cases w.dir (j+1+i) <;> decide
  · simp [lands,atD,siteD]
  · cases w.dir (j+1+i) <;> cases a : w.dir j <;> simp [edge,a]

theorem free_O (age : i = n+1) (atO : y.val = siteO w (j+1+n)) :
    x = 2^i ∧ scan (bit w j) (i+1) j = .free (j+1+n) := by
  refine free_of_edge (u := 2*(!w.dir (j+1+n)).toNat)
    small hx mark age ?_ ?_ ?_
  · cases w.dir (j+1+n) <;> decide
  · simp [lands,atO,siteO,mul_comm 2]
  · cases w.dir (j+1+n) <;> cases a : w.dir j <;> simp [edge,a]

theorem free_X {a z : ℕ} (age : i = n+(a+2)) (hz : z ≤ 2^a)
    (atX : y.val = markerSite w (j+1+n) a z) :
    x = 2^i ∧ scan (bit w j) (i+1) j = .free (j+1+n) := by
  refine free_of_edge (u := (if w.dir (j+1+n) = false then 3 else 0)*2^a+z)
    small hx mark age ?_ ?_ ?_
  · rw [pow_add]
    split <;> omega
  · unfold lands
    rw [atX,markerSite,Nat.mod_mod,outerChild,add_assoc _ 1024 z,Nat.add_mod,
      Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod,pow_add]
    apply congrArg (fun v : ℕ => v % 2049)
    ring
  · have pos : 0 < 2^a := by positivity
    cases w.dir (j+1+n) <;> cases b : w.dir j <;> simp [edge,b,pow_add]
    omega

end BoundaryFrame
namespace BoundaryFrame
open Contacts Donor

theorem arrival {w : Path} {j i x : ℕ} {y : Site}
    (small : 2 * 2^i < 2049) (hx : x ≤ 2^i)
    (mark : (frame w j).atSite i y (1024+x))
    (atA : y.val = siteA w (j+1+i)) :
    x = 2^i ∧ initialZeros w j (i+1) := by
  have hu : (w.dir (j+1+i)).toNat ≤ 2^0 := by cases w.dir (j+1+i) <;> decide
  obtain ⟨near,run,e⟩ := boundary_run small hx mark i 0 _ rfl hu (by simp [lands,atA,siteA])
  refine ⟨near,?_⟩
  intro a ha
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with lt|rfl
  · exact run a lt
  cases b : w.dir j <;> cases c : w.dir (j+1+a) <;> simp [edge,b,c] at e ⊢

end BoundaryFrame
namespace BoundaryFrame
open Contacts

/-- The last trial is the label's exit decision. It is independent of
the target directions used to find the shared slot. -/
def withExit (w : Path) (j d : ℕ) (exit : Bool) (t : ℕ) :=
  if t = j+1+d then exit else bit w j t

theorem exit_case {w : Path} {j d : ℕ} (run : initialZeros w j d) (exit : Bool) :
    scan (withExit w j d exit) d j =
      if exit then .forced (j+d) else .normal := by
  have hz : ∀ a < d, withExit w j d exit (j+1+a) = false := by
    intro a ha
    simp [withExit,Nat.ne_of_lt ha,bit,run a ha]
  refine (skip (withExit w j d exit) j d 0 hz).trans ?_
  simp [scan,readWord,withExit,show j+d+1 = j+1+d by omega]

theorem free_congr (t : ℕ) : ∀ (s r : ℕ → Bool) (n k : ℕ),
    (∀ a < n, s (k+1+a) = r (k+1+a)) →
    scan s n k = .free t → scan r n k = .free t := by
  intro s r n
  induction n with
  | zero =>
    intro k _ h
    simp [scan,readWord] at h
    split at h <;> contradiction
  | succ n ih =>
    intro k same h
    rw [scan_next] at h ⊢
    rw [← show s (k+1) = r (k+1) from same 0 (by omega)]
    split at h <;> rename_i e
    · simpa only [e,if_true] using h
    rw [if_neg e]
    apply ih _ _ h
    intro a ha
    rw [show k+1+1+a = k+1+(a+1) by omega]
    exact same _ (by omega)

theorem free_case {w : Path} {j d : ℕ} (exit : Bool) (t : ℕ)
    (found : scan (bit w j) d j = .free t) :
    scan (withExit w j d exit) d j = .free t := by
  apply free_congr t _ _ d j _ found
  intro a ha
  simp [withExit,Nat.ne_of_lt ha]

end BoundaryFrame
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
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
    (hm : m ∈ menu w j s T) (hv : (j+1+i,y.val) ∈ pickSites w s m) (exit : Bool) :
    x = 2^i ∧ scan (withExit w j (i+1) exit) (i+1) j = .free s := by
  suffices h : x = 2^i ∧ scan (bit w j) (i+1) j = .free s from
    ⟨h.1,free_case exit s h.2⟩
  have tip : j ≤ s → ∀ a z, z ≤ 2^a → j+1+i = s+2+a → y.val = markerSite w s a z →
      x = 2^i ∧ scan (bit w j) (i+1) j = .free s := by
    intro le a z hz date atX
    have eq : s = j+1+(s-(j+1)) := by omega
    rw [eq] at atX ⊢
    exact free_X small hx mark (by omega) hz atX
  rw [menu] at hm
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover

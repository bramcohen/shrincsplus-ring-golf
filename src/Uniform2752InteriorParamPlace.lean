import Uniform2752InteriorParamLabels
import Uniform2752InteriorFoldNearX
import Uniform2752InteriorBandEndsProfile
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
noncomputable section
open Finset Contacts Paths Batch Contacts.Cover Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {k : Fin 3} {q : ℕ} {a : Bucket q} {r : Ticket}

def firstTurn (w : Path) (j z f : ℕ) :=
  f ≤ z ∧ (∀ l < f, Near.ob w j l = false) ∧ Near.ob w j f = true

theorem turnCases (w : Path) (j z : ℕ) :
    (∃ f, firstTurn w j z f) ∨ ∀ l ≤ z, Near.ob w j l = false := by
  by_cases h : ∃ f, f ≤ z ∧ Near.ob w j f = true
  · obtain ⟨le,yes⟩ := Nat.find_spec h
    refine .inl ⟨Nat.find h,le,?_,yes⟩
    intro i hi
    cases e : Near.ob w j i with
    | false => rfl
    | true => exact (Nat.find_min h hi ⟨hi.le.trans le,e⟩).elim
  · refine .inr fun i hi => ?_
    cases e : Near.ob w j i with
    | false => rfl
    | true => exact (h ⟨i,hi,e⟩).elim

theorem sharedSlot {w : Path} {j z f : ℕ} {y : Site} (small : z < 6)
    (turn : firstTurn w j z f) (atY : (Near.frame w j).atSite z y (1024+2^z)) :
    y = siteD w (j+1+f) ∨ y = siteO w (j+1+f) ∨
      ∃ h, z = f+2+h ∧ Near.Entry (outer w (j+1+f)) h y := by
  obtain ⟨le,pre,hit⟩ := turn
  by_cases e : z = f
  · subst z
    exact .inl ((Near.near_D w j f (by omega) y atY).mpr ⟨pre,hit⟩)
  by_cases o : z = f+1
  · subst z
    exact .inr (.inl ((Near.near_O w j f (by omega) y atY).mpr ⟨pre,hit⟩))
  have eq : z = f+2+(z-(f+2)) := by omega
  refine .inr (.inr ⟨_,eq,?_⟩)
  rw [eq] at atY
  exact (Near.near_X w j f (z-(f+2)) (by omega) y atY).mpr ⟨pre,hit⟩

def endpoint (k : Fin 3) (a : Bucket q) (r : Ticket) (x : Arc) (l : Fin q) :=
  (Near.frame (Event.path k r) (deepDate k a r)).marker (Event.tapes k a)
    (deepDate k a r+1) x.1.val x.2.val l

theorem endpointCoord {x : Arc} {l : Fin q} (edge : Direct.near x)
    (hit : endpoint k a r x l) :
    (Near.frame (Event.path k r) (deepDate k a r)).atSite x.1.val
      ((Event.path k (a l)).site (deepDate k a r+1+x.1.val)) (1024+2^x.1.val) := by
  have h := hit.2.2
  unfold Direct.near at edge
  rw [edge,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

theorem endpointUnique (e : interiorD k q a r) {x y : Arc}
    (hx : x ∈ thinned k a r (deepDate k a r)) (hy : y ∈ thinned k a r (deepDate k a r))
    (a1 : Direct.near x) (a2 : Direct.near y) : x = y := by
  have valid := firstProfile (deepDate_spec k a r e).2.2
  exact Profile.alone valid.1 valid.2.1 (.inr rfl) hx hy a1 a2
end
noncomputable section
open Finset Contacts Paths Batch Contacts.Cover Contacts.Sieve.Large
open Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

variable {k : Fin 3} {q : ℕ} {a : Bucket q} {r : Ticket}

def plain (q : ℕ) : Placement q :=
  ⟨none,0,none,fun _ => false,fun _ _ => none⟩

def retained (k : Fin 3) (a : Bucket q) (r : Ticket) (x : Arc) :=
  x ∈ thinned k a r (deepDate k a r) ∧ Direct.near x

def shared (k : Fin 3) (a : Bucket q) (r : Ticket) (L : Placement q) : Prop :=
  let j := deepDate k a r
  let w := Event.path k r
  (L = plain q ∧ ¬ ∃ x, retained k a r x) ∨
    ∃ x l, retained k a r x ∧ leastLabel (endpoint k a r x) = some l ∧
      endpoint k a r x l ∧
      let z := x.1.val
      let y := (Event.path k (a l)).site (j+1+z)
      (∃ f : Fin 6, firstTurn w j z f.val ∧
        (y = siteD w (j+1+f.val) ∨ y = siteO w (j+1+f.val) ∨
          ∃ h, z = f.val+2+h ∧ Near.Entry (outer w (j+1+f.val)) h y) ∧
        ∃ t : Fin 44, t.val = j+1+f.val ∧
          L = { plain q with free := some t, nearCase := ⟨1+f.val,by omega⟩ }) ∨
      ((∀ i ≤ z, Near.ob w j i = false) ∧ y = Near.siteA w (j+1+z) ∧
        ∃ t : Fin 44, t.val = j+1+z ∧ L = { plain q with nearCase := 7,
          forced := if Helpers.ArrivesAt k r (a l) t.val then some (t,l) else none })

theorem sharingExists (e : interiorD k q a r) : ∃ L, shared k a r L := by
  by_cases h : ∃ x, retained k a r x
  · obtain ⟨x,hx⟩ := h
    let j := deepDate k a r
    have small : j ≤ 27 := (deepDate_spec k a r e).2.1
    have poolMem := (minimal_exists (firstPool k a r j)).choose_spec.1 hx.1
    have someLabel : ∃ l, endpoint k a r x l := (mem_filter.mp poolMem).2
    obtain ⟨l,least,hit,_⟩ := labelSpec someLabel
    have coord := endpointCoord hx.2 hit
    rcases turnCases (Event.path k r) j x.1.val with ⟨f,turn⟩|allZero
    · have lt := turn.1.trans_lt x.1.isLt
      let t : Fin 44 := ⟨j+1+f,by omega⟩
      exact ⟨{ plain q with free := some t, nearCase := ⟨1+f,by omega⟩ },
        .inr ⟨x,l,hx,least,hit,.inl ⟨⟨f,lt⟩,turn,sharedSlot x.1.isLt turn coord,t,rfl,rfl⟩⟩⟩
    · let t : Fin 44 := ⟨j+1+x.1.val,by have := x.1.isLt; omega⟩
      have atA := (Near.near_A (Event.path k r) j x.1.val (by have := x.1.isLt; omega)
        _ coord).mpr allZero
      exact ⟨{ plain q with nearCase := 7,
        forced := if Helpers.ArrivesAt k r (a l) t.val then some (t,l) else none },
        .inr ⟨x,l,hx,least,hit,.inr ⟨allZero,atA,t,rfl,rfl⟩⟩⟩
  · exact ⟨plain q,.inl ⟨rfl,h⟩⟩

def placement (k : Fin 3) (a : Bucket q) (r : Ticket) : Placement q :=
  if e : interiorD k q a r then (sharingExists e).choose else plain q

theorem placed (e : interiorD k q a r) : shared k a r (placement k a r) := by
  rw [placement,dif_pos e]
  exact (sharingExists e).choose_spec

def fromTickets (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (menu : Finset Arc → ℕ) := physicalSource k q lo hi (placement k) menu
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

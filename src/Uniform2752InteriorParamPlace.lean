import Uniform2752InteriorParamNear

/-! Place the unique shared first endpoint in the physical family. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Contacts.Cover Contacts.Sieve.Large
open Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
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

#print axioms sharingExists
#print axioms placed
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

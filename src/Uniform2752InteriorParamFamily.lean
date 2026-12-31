import Uniform2752InteriorParamRecipe

/-! A family on interiorD intersected with the actual spill test. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Sites Contacts.Cover
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {k : Fin 3} {q : ℕ}

namespace Recipe
variable (d : Recipe k q) (a : Bucket q) (r : Ticket)

structure SlotFacts (t : Fin 44) : Prop where
  date : (d.slot t).j = d.raw.date.val
  frame : (d.slot t).frame.site = Contacts.Cover.outer (Event.path k r) t.val
  bit : (d.slot t).side ≤ 1
  early :
    let p := Event.tapes k a
    let w := Event.path k r
    let S := d.slot t
    S.j < t.val → t.val < 36 → Unres p w (Event.digits ∘ a) (Event.digits r) t.val →
      ¬ Visited p t.val (siteD w t.val) → ¬ Visited p (t.val+1) (siteO w t.val) →
      0 < S.K.weight ∧ Sieve.Later.Words.complete S.K q S.left = true ∧
        S.left ≤ ((Sieve.Later.Grid.occupied S.frame p t.val).biUnion
          Sieve.Later.Grid.segment).card

structure Facts : Prop where
  deep : deepAt d.raw.date.val k q a r
  lower : (if d.raw.triple then 5-k.val else 1) ≤ d.raw.date.val
  first : d.raw.triple = false → d.FirstFacts a r
  slots : ∀ t, d.SlotFacts a r t

theorem slot_paid (f : d.Facts a r) (t : Fin 44) :
    1 ≤ ∑ x, slotMass (Event.tapes k a) (Event.path k r)
      (Event.digits ∘ a) (Event.digits r) (d.slot t) t.val x := by
  have s := f.slots t
  refine slot_cover (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) (d.slot t) t.val t.isLt ?_ ?_ s.frame s.bit s.early
  · rw [s.date]
    exact f.deep.2
  · exact fun _ => f.deep.1.1 _ t.isLt

theorem valid_key (hq : q ≤ 28) (f : d.Facts a r) :
    (descKey (d.draw a r hq).base).Valid k q := by
  apply descKey_valid_of
  · exact mem_Ico.mpr ⟨f.lower,d.raw.date.isLt⟩
  intro b
  change (exits k a r (4*b.val) 4).card ≤ q
  simpa using card_le_univ (exits k a r (4*b.val) 4)

theorem positive (hq : q ≤ 28) (f : d.Facts a r) : (d.draw a r hq).Pos :=
  ⟨d.first_pos a r f.first,fun t x => slotMass_nonneg _ _ _ _ _ _ x,
    fun _ _ => orderMass_nonneg _ _,fun _ => orderMass_nonneg _ _⟩
end Recipe

structure Source (k : Fin 3) (q : ℕ) where
  size : q ≤ 28
  get : Bucket q → Ticket → Recipe k q
  facts : ∀ a r, interiorD k q a r → Helpers.A k q a r → (get a r).Facts a r

namespace Source
variable (S : Source k q)

def family : Family k q where
  E a r := interiorD k q a r ∧ Helpers.A k q a r
  data a r := (S.get a r).draw a r S.size
  pos a r e := (S.get a r).positive a r S.size (S.facts a r e.1 e.2)
  valid a r e := (S.get a r).valid_key a r S.size (S.facts a r e.1 e.2)

theorem bounds : DrawBounds S.family :=
  measured_bounds S.size fun a r e => ⟨e.2,(S.get a r).raw,rfl⟩

theorem pays : S.family.Pays := by
  intro a r event
  have f := S.facts a r event.1 event.2
  refine ⟨(S.get a r).first_paid a r f.deep f.first,(S.get a r).slot_paid a r f,?_,?_⟩
  · intro s
    exact order_sum _ (extra_limit event.2 s ((S.get a r).removeAt s))
  · exact guard_sum (Event.terminal k ∘ a) (Event.terminal k r)
      (C := (centersAt k a r 44).toList) f.deep.1.2

theorem covers {a : Bucket q} {r : Ticket} (event : interiorD k q a r)
    (ok : Helpers.A k q a r) : 1 ≤ ∑ t, S.family.mass t a r := by
  obtain ⟨one,two,three,four⟩ := S.pays a r ⟨event,ok⟩
  exact S.family.cover ⟨event,ok⟩ one two three four

end Source
#print axioms Recipe.slot_paid
#print axioms Recipe.valid_key
#print axioms Recipe.positive
#print axioms Source.bounds
#print axioms Source.pays
#print axioms Source.covers
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

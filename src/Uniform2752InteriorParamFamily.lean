import Uniform2752InteriorParamPhysical
import Uniform2752InteriorJointFirst
import Uniform2752InteriorJointSlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
noncomputable section
open Finset Contacts Paths Batch Sites
open _root_.Alias29.Digest (Ticket)
open Contacts.Sieve.Small Contacts.Sieve.Large
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

structure Recipe (k : Fin 3) (q : ℕ) where
  raw : Desc k q
  wit : Choice q → ReqSite → Option (Fin q)
  firstFrame : FrameOf
  knownCap : ℕ → ℕ
  budget : ℕ
  length : ℕ
  slot : Fin 44 → SlotData

namespace Recipe
variable {k : Fin 3} {q : ℕ} (d : Recipe k q) (a : Bucket q) (r : Ticket)

def firstMass (x : InjTuple 28 Marker) :=
  if d.raw.triple then orderMass ∅ x else
    seqMass d.raw.largeArcs d.budget d.length
      (Sieve.Small.occupied d.firstFrame (Event.tapes k a) (d.raw.date.val+1)) x

def removeAt (s : Fin 44) : Finset (Fin q) :=
  match d.raw.compulsoryArr with
  | none => ∅
  | some (t,i) => if t = s then {i} else ∅

def draw (hq : q ≤ 28) : DrawData k q where
  base := measured hq a r d.raw
  wit := d.wit
  g1 := d.firstMass a
  g2 t := slotMass (Event.tapes k a) (Event.path k r)
    (Event.digits ∘ a) (Event.digits r) (d.slot t) t.val
  g3 s := orderMass (arrive k a r s.val \ d.removeAt s)
  g4 := orderMass (guardMin (Event.terminal k ∘ a) (Event.terminal k r)
    (centersAt k a r 44).toList)

structure FirstFacts : Prop where
  frame : d.firstFrame.site = Sibling (Event.path k r) d.raw.date.val
  known : ∀ s, 1 ≤ s → s ≤ 43 → (Wave.known (Event.tapes k a) s).card ≤ d.knownCap s
  thin : covered d.raw.largeArcs =
    covered (pool d.firstFrame (Event.tapes k a) (d.raw.date.val+1))
  cost : d.budget ≤ demand d.knownCap (Fintype.card (Fin q))
    (fun h => (Sieve.resid h (gaps d.raw.largeArcs)).card) - 4 * eta (gaps d.raw.largeArcs)
  short : d.length ≤ 28
  legal : d.length = 0 ∨ 8 * (d.length-1) < d.budget

theorem first_pos (facts : d.raw.triple = false → d.FirstFacts a r)
    (x : InjTuple 28 Marker) : 0 ≤ d.firstMass a x := by
  unfold firstMass
  cases h : d.raw.triple
  · exact seqMass_nonneg _ (facts h).legal _ _
  · exact orderMass_nonneg _ _

theorem first_paid (deep : deepAt d.raw.date.val k q a r)
    (facts : d.raw.triple = false → d.FirstFacts a r) :
    1 ≤ ∑ x, d.firstMass a x := by
  cases h : d.raw.triple with
  | true =>
    simp only [firstMass,h,if_true]
    exact order_sum _ (by simp)
  | false =>
    simp only [firstMass,h,Bool.false_eq_true,if_false]
    have f := facts h
    have valid := deep.1.1 d.raw.date.val deep.2.1
    have no := deep.2.2.1
    refine le_trans ?_ (seq_sum _ f.short f.legal _)
    refine first_sum (p := Event.tapes k a) (f := d.firstFrame) (A := d.raw.largeArcs) d.raw.date.val (by omega) ?_ ?_ d.knownCap f.known f.thin _ _ f.cost f.legal
    · rw [f.frame,show 46-(d.raw.date.val+1) = 45-d.raw.date.val by omega]
      exact valid.resolve_right (fun send => no (.inr send))
    · rw [f.frame]
      exact fun visit => no (.inl visit)

end Recipe
end
noncomputable section
open Finset Contacts Paths Batch Sites Contacts.Cover
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

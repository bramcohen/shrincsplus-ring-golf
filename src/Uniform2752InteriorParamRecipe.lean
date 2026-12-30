import Uniform2752InteriorParamPhysical
import Uniform2752InteriorJointFirst
import Uniform2752InteriorJointSlot

/-! Actual four-factor law. See InteriorSeeded2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Sites
open _root_.Alias29.Digest (Ticket)
open Contacts.Sieve.Small Contacts.Sieve.Large
open scoped Classical
noncomputable section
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

#print axioms first_pos
#print axioms first_paid
end Recipe
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

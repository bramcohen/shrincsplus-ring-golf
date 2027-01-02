import Uniform2752InteriorJointPlainPins

/-! JointPositiveTerms2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover Contacts.Sieve.Large PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
variable {k : Fin 3} {q : ℕ}

abbrev TermIndex (q : ℕ) := InjTuple 28 Sieve.Small.Marker ×
  (Fin 44 → OrdTerm) × (Fin 44 → InjTuple 14 (Fin q))

def orderedTerm (S : Source k q) (Y : Bucket q × Ticket) (a : Bucket q) (r : Ticket)
    (u : TermIndex q) : ℚ :=
  let d := S.get Y.1 Y.2
  d.firstMass a u.1 *
    (∏ i, slotMass (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r)
      (d.slot i) i.val (u.2.1 i)) *
    ∏ i, (S.family.data Y.1 Y.2).g3 i (u.2.2 i)

theorem orderedTerms (S : Source k q) (Y : Bucket q × Ticket) (a : Bucket q) (r : Ticket)
    (ev : S.family.E Y.1 Y.2) :
    (∀ u, 0 ≤ orderedTerm S Y a r u) ∧
      ∑ u, orderedTerm S Y a r u = plainBill (S.get Y.1 Y.2) a r := by
  let d := S.get Y.1 Y.2
  have facts := S.facts Y.1 Y.2 ev.1 ev.2
  have first : (∀ u, 0 ≤ d.firstMass a u) ∧ ∑ u, d.firstMass a u = firstBill d a := by
    cases h : d.raw.triple with
    | true =>
      simp only [Recipe.firstMass,firstBill,h,if_true]
      exact ⟨fun u => orderMass_nonneg _ _,orderExact ∅ (by simp)⟩
    | false =>
      simp only [Recipe.firstMass,firstBill,h,Bool.false_eq_true,if_false]
      exact ⟨fun u => seqMass_nonneg _ (facts.first h).legal _ _,
        seqExact _ _ _ (facts.first h).short _⟩
  let F := fun (i : Fin 44) => slotMass (Event.tapes k a) (Event.path k r)
    (Event.digits ∘ a) (Event.digits r) (d.slot i) i.val
  let G := (S.family.data Y.1 Y.2).g3
  constructor
  · intro u
    exact mul_nonneg (mul_nonneg (first.1 u.1)
      (prod_nonneg fun i _ => slotMass_nonneg _ _ _ _ _ _ _))
      (prod_nonneg fun i _ => orderMass_nonneg _ _)
  have arr : ∑ e : Fin 44 → InjTuple 14 (Fin q), ∏ i, G i (e i) = 1 := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => orderExact _ (extra_limit ev.2 i (d.removeAt i))
  have slots : (∑ b : Fin 44 → OrdTerm, ∏ i, F i (b i)) =
      ∏ i : Fin 44, slotBill (Event.tapes k a) (Event.path k r)
        (Event.digits ∘ a) (Event.digits r) (d.slot i) i.val := by
    rw [← Fintype.prod_sum]
    exact prod_congr rfl fun i _ => slotExact _ _ _ _ _ _ i.isLt (facts.slots i).bit
  change (∑ u : TermIndex q, d.firstMass a u.1 * (∏ i, F i (u.2.1 i)) *
    ∏ i, G i (u.2.2 i)) = _
  simp only [TermIndex,Fintype.sum_prod_type,← mul_sum,arr,mul_one,slots,← sum_mul,first.2] <;> rfl

theorem forcedTerms (lo : 4 ≤ q) (hi : q ≤ 28) (menu : Finset Arc → ℕ)
    (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
    (t : Columns (finalState u).2.2.1.val z.2) (f : RosterFor q u z.2)
    (a : Bucket q) (r : Ticket) :
    let S := fromTickets k q lo hi menu
    let Y := putCols k f (a,r) (Sum.elim t.2.1 t.2.2,t.1)
    let w := forcedDraw S c u z t f a r
    let F := fun i => if w = 0 then 0 else orderedTerm S Y a r i
    (∀ i, 0 ≤ F i) ∧ ∑ i, F i = w := by
  intro S Y w F
  by_cases nz : w = 0
  · simp [F,nz]
  have base : matchBase S c u z Y.1 Y.2 := by
    change fixedDraw S c u z t f Y.1 Y.2 ≠ 0 at nz
    rw [fixedProjected,rosterBill] at nz
    split at nz
    · rename_i hit
      exact hit.1
    · exact (nz rfl).elim
  have eq : w = plainBill (S.get Y.1 Y.2) a r := forcedPlain (k := k) lo hi menu c u z t f a r nz
  simp only [F,if_neg nz]
  exact ⟨(orderedTerms S Y a r base.1).1, (orderedTerms S Y a r base.1).2.trans eq.symm⟩

#print axioms orderedTerms
#print axioms forcedTerms
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

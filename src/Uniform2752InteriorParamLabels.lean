import Uniform2752InteriorParamWitness
import Uniform2752InteriorParamIntegrated

/-! Least witnesses, with one position per actual late marker. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

variable {k : Fin 3} {q : ℕ} {a : Bucket q} {r : Ticket} {x : Desc k q}

theorem seqSeen {A : Finset Arc} {c n : ℕ} {S : Finset Sieve.Small.Marker}
    {v : InjTuple 28 Sieve.Small.Marker} (nz : seqMass A c n S v ≠ 0)
    (i : Fin v.1.val) : v.2.1 i ∈ S := by
  unfold seqMass at nz
  split at nz
  · rename_i eq
    subst n
    split at nz
    · rename_i h
      exact (Sieve.Small.ordered_distinct (mem_filter.mp h).1).1 i
    · exact (nz rfl).elim
  · exact (nz rfl).elim

theorem smallSeen {d : Recipe k q} {v : InjTuple 28 Sieve.Small.Marker}
    (nz : d.firstMass a v ≠ 0) (i : Fin v.1.val) :
    v.2.1 i ∈ Sieve.Small.occupied d.firstFrame (Event.tapes k a) (d.raw.date.val+1) := by
  unfold Recipe.firstMass at nz
  split at nz
  · unfold orderMass at nz
    split at nz
    · rename_i h
      exact (notMem_empty _ (h.2 i)).elim
    · exact (nz rfl).elim
  · exact seqSeen nz i

abbrev FullIndex (x : Desc k q) :=
  ↥x.largeArcs ⊕ Fin x.smallSeq.1.val ⊕ (Σ t : Fin 44, Needs (x.ordChoice t))

def activeRequest (d : Recipe k q) (x : Desc k q) (a : Bucket q) (r : Ticket) :
    FullIndex x → Fin q → Prop
  | .inl z => d.firstFrame.marker (Event.tapes k a) (x.date.val+1) z.val.1.val z.val.2.val
  | .inr (.inl i) =>
    let z := x.smallSeq.2.1 i
    d.firstFrame.marker (Event.tapes k a) (x.date.val+1) (6+z.1.val) z.2.val
  | .inr (.inr ⟨t,i⟩) =>
    request (Event.tapes k a) (Event.path k r) (d.slot t) t.val (x.ordChoice t) i

theorem filledSeen {d : Recipe k q} {hi : q ≤ 28} {choice : Choice q}
    (large : d.raw.largeArcs ⊆ pool d.firstFrame (Event.tapes k a) (d.raw.date.val+1))
    (nz : (d.draw a r hi).weight choice ≠ 0) :
    let y := fill (d.draw a r hi).base d.wit choice
    ∀ i : FullIndex y, ∃ l, activeRequest d y a r i l := by
  intro y i
  unfold DrawData.weight at nz
  have both := left_ne_zero_of_mul (left_ne_zero_of_mul nz)
  rcases i with z | (i | ⟨t,i⟩)
  · exact (mem_filter.mp (large z.property)).2
  · exact (mem_filter.mp (smallSeen (d := d) (a := a) (v := choice.1)
      (left_ne_zero_of_mul both) i)).2
  · have on : (d.draw a r hi).g2 t (choice.2.1 t) ≠ 0 := by
      intro zero
      exact right_ne_zero_of_mul both (prod_eq_zero (mem_univ t) zero)
    exact requested (p := Event.tapes k a) (w := Event.path k r)
      (u := Event.digits ∘ a) (v := Event.digits r) (S := d.slot t) (t := t.val)
      (o := choice.2.1 t) on i

theorem actualLabels {lo : 4 ≤ q} {hi : q ≤ 28} {pl : Bucket q → Ticket → Placement q}
    {menu : Finset Arc → ℕ}
    (nz : (physicalSource k q lo hi pl menu).family.mass x a r ≠ 0)
    (i : FullIndex x) :
    let P := activeRequest (onTape k a r (pl a r) menu) x a r i
    ∃ l, leastLabel P = some l ∧ P l ∧ ∀ j, P j → l ≤ j := by
  apply labelSpec
  unfold Family.mass at nz
  split at nz
  · let d := onTape k a r (pl a r) menu
    obtain ⟨choice,_,term⟩ := exists_ne_zero_of_sum_ne_zero nz
    have eq : fill (d.draw a r hi).base d.wit choice = x := by
      by_contra no
      exact term (if_neg no)
    subst x
    have paid : (d.draw a r hi).weight choice ≠ 0 := by
      intro z
      apply term
      split <;> first | exact z | rfl
    exact filledSeen (d := d) (a := a) (r := r) (hi := hi) (choice := choice)
      (minimal_exists (firstPool k a r (deepDate k a r))).choose_spec.1 paid i
  · exact (nz rfl).elim

#print axioms seqSeen
#print axioms smallSeen
#print axioms filledSeen
#print axioms actualLabels
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

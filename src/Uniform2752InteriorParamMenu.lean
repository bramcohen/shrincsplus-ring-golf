import Uniform2752InteriorParamPlace
import Uniform2752InteriorBandSieveUpperRef
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
noncomputable section
open Finset Contacts Paths Batch Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable {q n t : ℕ} {p : Tapes (Fin q)} {f : FrameOf} {A : Finset Arc}

theorem markerCapacity (large : A ⊆ pool f p t) {v : Fin n → Sieve.Small.Marker}
    (small : v ∈ Sieve.Small.supported n (Sieve.Small.occupied f p t)) :
    A.card + n ≤ q := by
  obtain ⟨seen,inj⟩ := Sieve.Small.ordered_distinct (mem_filter.mp small).1
  let age : ↥A ⊕ Fin n → ℕ := Sum.elim (fun x => x.val.1.val) (fun i => 6+(v i).1.val)
  let pos : ↥A ⊕ Fin n → ℤ := Sum.elim (fun x => (x.val.2.val : ℤ)) (fun i => ((v i).2.val : ℤ))
  have has : ∀ x, ∃ l, f.marker p t (age x) (pos x) l := by
    rintro (x|i)
    · exact (mem_filter.mp (large x.property)).2
    · exact (mem_filter.mp (seen i)).2
  choose label mark using has
  have limit : ∀ x, age x ≤ 9 := by
    rintro (x|i) <;> simp only [age,Sum.elim] <;> omega
  have unique : Function.Injective (fun x => (age x,pos x)) := by
    rintro (x|i) (y|j) eq <;>
      simp only [age,pos,Sum.elim,Prod.mk.injEq] at eq
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext eq.1) (Fin.ext (by omega))))
    · omega
    · omega
    · exact congrArg Sum.inr (inj (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  have bound := Fintype.card_le_of_injective
    (FrameOf.injectiveMarks age pos label mark limit unique)
  simpa only [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin] using bound

variable {k : Fin 3} {a : Bucket q} {r : Ticket}

theorem legalCapacity (lo : 4 ≤ q) (hi : q ≤ 28) (e : interiorD k q a r)
    (len : ℕ) (legal : len = 0 ∨
      8*(len-1) < firstBudget q (thinned k a r (deepDate k a r))) :
    (thinned k a r (deepDate k a r)).card + len ≤ q := by
  let j := deepDate k a r
  let d := onTape k a r (plain q) (fun _ => 0)
  obtain ⟨_,hj,deep⟩ := deepDate_spec k a r e
  have facts : d.FirstFacts a r :=
    bookFirst lo hi deep rfl rfl rfl rfl ⟨0,rfl⟩
  have valid := deep.1.1 j deep.2.1
  have no := deep.2.2.1
  have total : 1 ≤ ∑ v ∈ Sieve.Small.supported len
      (Sieve.Small.occupied d.firstFrame (Event.tapes k a) (j+1)),
      tupleWeight d.raw.largeArcs d.budget len v := by
    refine first_sum (p := Event.tapes k a) (f := d.firstFrame) (A := d.raw.largeArcs)
      j hj ?_ ?_ d.knownCap facts.known facts.thin d.budget len facts.cost legal
    · rw [facts.frame,show 46-(j+1) = 45-j by omega]
      exact valid.resolve_right (fun send => no (.inr send))
    · rw [facts.frame]
      exact fun visit => no (.inl visit)
  obtain ⟨v,mem,_⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_gt (zero_lt_one.trans_le total))
  exact markerCapacity (f := d.firstFrame) (p := Event.tapes k a) (t := j+1)
    (minimal_exists (firstPool k a r j)).choose_spec.1 mem

theorem menuRoom (lo : 4 ≤ q) (hi : q ≤ 28) (e : interiorD k q a r) :
    let A := thinned k a r (deepDate k a r)
    A.card ≤ q ∧ firstBudget q A ≤ 8*(q-A.card) := by
  intro A
  have bound (n : ℕ) (legal : n = 0 ∨ 8*(n-1) < firstBudget q A) : A.card + n ≤ q :=
    legalCapacity lo hi e n legal
  constructor
  · simpa using bound 0 (.inl rfl)
  · by_contra bad
    have := bound (q-A.card+1) (.inr (by omega))
    omega
end
noncomputable section
open Finset Contacts Paths Batch Contacts.Sieve.Large Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29.Digest (Ticket)
open Uniform2752InteriorBandSieveUpperRef (smallLoop small)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

def Legal (q m c k : ℕ) := m+k ≤ q ∧ (k = 0 ∨ 8*(k-1) < c)

theorem loopLegal (q rate m g c d fuel k num den : ℕ) (ok : Legal q m c k) :
    Legal q m c (smallLoop q rate m g c d fuel k num den).1 := by
  induction fuel generalizing k num den with
  | zero => exact ok
  | succ fuel ih =>
    rw [smallLoop]
    split
    · rename_i step
      dsimp only
      split
      · exact ok
      · exact ih _ _ _ ⟨step.2,.inr (by omega)⟩
    · exact ok

def trial (q rate : ℕ) (A : Finset Arc) :=
  small q rate A.card (firstBudget q A) (missing A).card

def menuAt (q rate : ℕ) (A : Finset Arc) : ℕ :=
  ((trial q rate A).map Prod.fst).getD 0

variable {k : Fin 3} {q : ℕ} {a : Bucket q} {r : Ticket}

theorem menuExact (lo : 4 ≤ q) (hi : q ≤ 28) (e : interiorD k q a r) (rate : ℕ) :
    let A := thinned k a r (deepDate k a r)
    ∃ tail, trial q rate A = some tail ∧ Legal q A.card (firstBudget q A) tail.1 ∧
      clipped (firstBudget q A) (menuAt q rate A) = tail.1 := by
  intro A
  obtain ⟨size,cap⟩ := menuRoom lo hi e
  have size' : A.card ≤ q := size
  have cap' : firstBudget q A ≤ 8*(q-A.card) := cap
  have yes : ∃ tail, trial q rate A = some tail ∧ Legal q A.card (firstBudget q A) tail.1 := by
    unfold trial small
    rw [if_neg (by omega)]
    exact ⟨_,rfl,loopLegal _ _ _ _ _ _ _ _ _ _ ⟨size',.inl rfl⟩⟩
  obtain ⟨tail,eq,legal⟩ := yes
  refine ⟨tail,eq,legal,?_⟩
  rw [menuAt,eq]
  exact clippedExact (by have := legal.1; omega) legal.2

theorem ticketJoint {f : Kernel}
    (checks : ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
      ∃ rate, ∀ c ∈ cases selected k q,
        Nonempty (SourceCheck (fromTickets k q lo hi (menuAt q rate)) c f))
    (price : 257 * exactSum f ≤ 572283269120) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  refine integrated ?_ price
  intro k q lo hi
  obtain ⟨rate,ok⟩ := checks k q lo hi
  exact ⟨placement k,menuAt q rate,ok⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

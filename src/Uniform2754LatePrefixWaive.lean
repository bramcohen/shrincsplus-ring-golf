import Uniform2754LatePrefixDue
import Uniform2754LatePrefixDiscountOff

/-! Reserve the rebate for the outer pending lane when a pair is
due. A direct alternate departure can use it on an unpaired date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

variable {D : Finset (Fin n)}

def Plan.alternate : Plan n → Finset (Fin n)
  | .direct _ u false true => {u}
  | _ => ∅

def waive (discount a : Bool) (pending : Option (Bool → Fin n)) (plan : Plan n) :=
  if discount then
    match pending with
    | some l => {l (!a)}
    | none => plan.alternate
  else ∅

def waived (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (t : ℕ) (discount : Bool) :=
  waive discount (previous x t) (due tr t) (selection k x y tr t)

theorem outer_hit (h : Legal k x y tr) {l : Bool → Fin n} (e : due tr t = some l) :
    let u := l (!(previous x t))
    u ∈ touched k x y tr t ∧ 2 ≤ (gap k x (y u) (t+1)).natAbs := by
  obtain ⟨v,rfl,eq⟩ := due_iff.mp e
  refine ⟨mem_union_left _ (mem_union_right _ (due_wait.mpr ⟨l,_,e,rfl⟩)),?_⟩
  rw [pair_gap h eq]
  exact (PairPrice.offsets _ _ true _).2.2.1

theorem alternate_hit (h : Legal k x y tr)
    (m : i ∈ (selection k x y tr t).alternate) :
    i ∈ touched k x y tr t ∧ 2 ≤ (gap k x (y i) (t+1)).natAbs := by
  unfold selection at m
  cases e : atTime tr t with
  | none => simp [e,Plan.alternate] at m
  | some a =>
    cases a with
    | inr l => simp [e,Plan.alternate] at m
    | inl q =>
      obtain ⟨u,v⟩ := q
      cases v
      · have lift := (actual_service h e).2.2.1
        cases f : decide (¬central k x y u t) <;> simp [e,f,Plan.alternate] at m
        subst i
        refine ⟨mem_union_right _ (singles_iff.mpr ⟨_,e⟩),?_⟩
        rw [lift,direct_size,f]
        decide
      · simp [e,Plan.alternate] at m

theorem waived_spec (h : Legal k x y tr) (b : Bool)
    (m : i ∈ waived k x y tr t b) :
    b = true ∧ i ∈ touched k x y tr t ∧ 2 ≤ (gap k x (y i) (t+1)).natAbs := by
  cases b
  · simp [waived,waive] at m
  refine ⟨rfl,?_⟩
  cases e : due tr t with
  | none => exact alternate_hit h (by simpa [waived,waive,e] using m)
  | some l =>
    have eq : i = l (!(previous x t)) := by simpa [waived,waive,e] using m
    subst i
    exact outer_hit h e

theorem waived_size (b a : Bool) (pending : Option (Bool → Fin n)) (plan : Plan n) :
    waive b a pending plan = ∅ ∨ ∃ u, waive b a pending plan = {u} := by
  cases b
  · exact Or.inl rfl
  cases pending with
  | some l => exact Or.inr ⟨_,rfl⟩
  | none =>
    cases plan with
    | idle => exact Or.inl rfl
    | pair => exact Or.inl rfl
    | direct f u v w =>
      cases v <;> cases w <;> first | exact Or.inl rfl | exact Or.inr ⟨u,rfl⟩

theorem Discounts.next (d : Discounts k x y tr t D) (legal : Legal k x y tr)
    (st : Recorded k x y tr t s) (le : t ≤ j) :
    Discounts k x y tr (t+1) (D ∪ waived k x y tr t (rebate (rowFor k n j) t s)) := by
  let b := rebate (rowFor k n j) t s
  let A := waived k x y tr t b
  have size : A = ∅ ∨ ∃ u, A = {u} := waived_size _ _ _ _
  change Discounts k x y tr (t+1) (D ∪ A)
  rcases size with e|⟨u,e⟩
  · rw [e,union_empty]; exact d.skip
  have m : u ∈ A := by rw [e]; simp
  obtain ⟨paid,hit,big⟩ := waived_spec legal b m
  rw [e,union_comm,singleton_union]
  exact d.add legal st le paid hit big

#print axioms Discounts.next
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

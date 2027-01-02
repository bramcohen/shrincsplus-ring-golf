import Uniform2754BlockFoldGeneric

/-! Shared continuation comparison and weighted history-fibre accounting.
See StoppedChainRows2752.md. -/
namespace Uniform2754.StoppedChain
open Finset
open scoped BigOperators
set_option autoImplicit false

/-- The order comparison only needs to hold on live calls. A stopped
payment can be included as a constant in a row. -/
theorem row_bound {X α : Type} [Preorder α] (live : Nat → X → Prop)
    (actual allowance : Nat → X → α) (row : Nat → X → (X → α) → α)
    (stop : ∀ x, live 0 x → actual 0 x ≤ allowance 0 x)
    (unfoldCall : ∀ n x, live (n+1) x →
      actual (n+1) x ≤ row n x (actual n))
    (transport : ∀ n x, live (n+1) x → ∀ f g : X → α,
      (∀ y, live n y → f y ≤ g y) → row n x f ≤ row n x g)
    (fee : ∀ n x, live (n+1) x →
      row n x (allowance n) ≤ allowance (n+1) x) :
    ∀ n x, live n x → actual n x ≤ allowance n x := by
  intro n
  induction n with
  | zero => exact stop
  | succ n ih =>
    intro x hx
    exact (unfoldCall n x hx).trans ((transport n x hx _ _ ih).trans (fee n x hx))

/-- A schedule and its local weighted transitions. -/
structure Manifest (D X E : Type) where
  date : D → Nat
  after : D → Nat
  endDate : Nat
  valid : D → X → E → Prop
  next : E → X
  weight : D → E → ℚ

namespace Manifest
variable {D X E : Type} (M : Manifest D X E)

def calendar : Nat → List D → Prop
  | s, [] => M.endDate = s
  | s, d :: ds => M.date d = s ∧ calendar (M.after d) ds

def allowed (z : X) : List D → List E → X → Prop
  | [], [], a => a = z
  | d :: ds, e :: es, a => M.valid d a e ∧ allowed z ds es (M.next e)
  | _, _, _ => False

def routeWeight : List D → List E → ℚ
  | [], [] => 1
  | d :: ds, e :: es => M.weight d e * routeWeight ds es
  | _, _ => 0

def recurring (F : Nat → X → ℚ) (ds : List D) : Prop :=
  ∀ d ∈ ds, ∀ a (U : Finset E), (∀ e ∈ U, M.valid d a e) →
    (∑ e ∈ U, M.weight d e * F (M.after d) (M.next e)) ≤ F (M.date d) a

/-- On each nonempty row, partition histories by their first call.
Injectivity on the residual fibre follows by restoring that common call. -/
theorem sweep {I : Type} (fallback : E) (z : I → X) (quote : I → ℚ)
    {F : Nat → X → ℚ} (base : ∀ a, 0 ≤ F M.endDate a)
    (atEnd : ∀ i, quote i ≤ F M.endDate (z i))
    (nonneg : ∀ d a e, M.valid d a e → 0 ≤ M.weight d e)
    {s : Nat} {ds : List D} (dates : M.calendar s ds) (step : M.recurring F ds)
    (a : X) (paths : I → List E) (S : Finset I)
    (ok : ∀ i ∈ S, M.allowed (z i) ds (paths i) a)
    (inj : ∀ i ∈ S, ∀ j ∈ S, z i = z j → paths i = paths j → i = j) :
    (∑ i ∈ S, M.routeWeight ds (paths i) * quote i) ≤ F s a := by
  classical
  induction ds generalizing s a paths S with
  | nil =>
    have stopped (i) (hi : i ∈ S) : paths i = [] ∧ a = z i := by
      have h := ok i hi
      cases route : paths i with
      | nil => exact ⟨rfl, by rw [route] at h; exact h⟩
      | cons => simp [route, allowed] at h
    change M.endDate = s at dates
    subst s
    rcases S.eq_empty_or_nonempty with empty | ⟨i, hi⟩
    · rw [empty, sum_empty]
      exact base _
    have terminal := stopped i hi
    rw [sum_eq_single_of_mem i hi, terminal.1, routeWeight, one_mul, terminal.2]
    · exact atEnd _
    intro j hj ne
    obtain ⟨route, endEq⟩ := stopped j hj
    exact False.elim (ne (inj j hj i hi (endEq.symm.trans terminal.2)
      (route.trans terminal.1.symm)))
  | cons d ds ih =>
    obtain ⟨rfl, tail⟩ := dates
    let head := fun i => (paths i).headD fallback
    let U := S.image head
    have parts (i) (hi : i ∈ S) :
        paths i = head i :: (paths i).tail ∧ M.valid d a (head i) ∧
          M.allowed (z i) ds (paths i).tail (M.next (head i)) := by
      have h := ok i hi
      unfold head
      cases route : paths i with
      | nil => simp [route, allowed] at h
      | cons e es => rw [route] at h; exact ⟨rfl, h⟩
    have valid (e) (he : e ∈ U) : M.valid d a e := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      exact (parts i hi).2.1
    refine le_trans ?_ (step d List.mem_cons_self a U valid)
    rw [← sum_fiberwise_of_maps_to (show ∀ i ∈ S, head i ∈ U from
      fun i hi => mem_image_of_mem head hi)]
    apply sum_le_sum
    intro e he
    have more : M.recurring F ds := fun j hj => step j (List.mem_cons_of_mem _ hj)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih tail more (M.next e)
      (fun i => (paths i).tail) (S.filter (fun i => head i = e)) ?_ ?_)
      (nonneg d a e (valid e he)))
    · rw [mul_sum]
      refine le_of_eq (sum_congr rfl ?_)
      intro i hi
      obtain ⟨mem, eq⟩ := mem_filter.mp hi
      conv_lhs => rw [(parts i mem).1, routeWeight, eq, mul_assoc]
    · intro i hi
      obtain ⟨mem, eq⟩ := mem_filter.mp hi
      rw [← eq]
      exact (parts i mem).2.2
    · intro i hi j hj endEq tailsEq
      obtain ⟨mi, ei⟩ := mem_filter.mp hi
      obtain ⟨mj, ej⟩ := mem_filter.mp hj
      apply inj i mi j mj endEq
      exact (parts i mi).1.trans ((congrArg₂ List.cons (ei.trans ej.symm) tailsEq).trans
        (parts j mj).1.symm)

#print axioms row_bound
#print axioms sweep
end Manifest
end Uniform2754.StoppedChain

import Uniform2752LargeFirstReadRouteMinimal

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem order_unique (xs ys : List Arc)
    (a : xs.Pairwise (fun x y => lo x < lo y ∧ hi x < hi y))
    (b : ys.Pairwise (fun x y => lo x < lo y ∧ hi x < hi y))
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (by simpa using same y)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (by simpa using same x)
    | cons y ys =>
      obtain ⟨left,ax⟩ := List.pairwise_cons.mp a
      obtain ⟨right,by'⟩ := List.pairwise_cons.mp b
      have eq : x = y := by
        by_contra ne
        have px := (same x).mp List.mem_cons_self
        have py := (same y).mpr List.mem_cons_self
        exact (left y ((List.mem_cons.mp py).resolve_left (Ne.symm ne))).1.not_ge
          (right x ((List.mem_cons.mp px).resolve_left ne)).1.le
      subst y
      refine congrArg (List.cons x) (ih ys ax by' fun z => ?_)
      by_cases e : z = x
      · subst z
        exact iff_of_false (fun hz => lt_irrefl _ (left _ hz).1) (fun hz => lt_irrefl _ (right _ hz).1)
      simpa [e] using same z

theorem Enumerated.canonical {xs : List Arc} (h : Enumerated xs) :
    ordered xs.toFinset = xs :=
  order_unique _ _ h.minimal.sorted h.increasing (fun x => by rw [mem_ordered,List.mem_toFinset])

theorem Enumerated.distinct {xs : List Arc} (h : Enumerated xs) : xs.Nodup :=
  h.increasing.imp (fun {x y} h e => by subst y; exact lt_irrefl _ h.1)

#print axioms Enumerated.canonical
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large

import Uniform2752InteriorBandSorting

/-! A length check on the actual polynomial suffices to certify
that resolution did not discard any emitted term. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff
set_option autoImplicit false

private def key (kv : List ℕ × ℕ) := keyOf (kv.1.map code)

private def collect (xs : Terms) := xs.foldr
    (fun kv (acc : Terms × Option ℕ) =>
      match acc.2 with
      | some k => if k = key kv then (kv :: acc.1.drop 1,some (key kv))
        else (kv :: acc.1,some (key kv))
      | none => (kv :: acc.1,some (key kv)))
    ([],none)

private theorem sub (xs : Terms) : (collect xs).1.Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    have h : (collect (x :: xs)).1 = x :: (collect xs).1 ∨
        (collect (x :: xs)).1 = x :: (collect xs).1.drop 1 := by
      unfold collect
      rw [List.foldr_cons]
      split
      · split <;> simp
      simp
    rcases h with e | e
    · rw [e]
      exact ih.cons_cons _
    rw [e]
    exact ((List.drop_sublist _ _).trans ih).cons_cons _

theorem resolve_perm (T : Terms) (length : (resolve T).length = T.length) :
    (resolve T).Perm T := by
  let cmp := fun x y => decide (key x ≤ key y)
  have s : (resolve T).Sublist (msort cmp 20 T) := sub _
  have p := sort_perm cmp 20 T
  rw [s.eq_of_length (length.trans p.length_eq.symm)]
  exact p

#print axioms resolve_perm
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop

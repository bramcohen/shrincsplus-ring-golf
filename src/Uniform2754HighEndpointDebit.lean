import Uniform2754HighEndpointLink
/-!
UNTESTED (not built by the author).

`EndpointPricedDebit proj D`: the two clauses of `Link.EndpointPriced` with the endpoint price replaced by
`endPrice + (if proj k (e+1) j m then 0 else D k (e+1) j m)`.  On the projected cells the statement is unchanged; on the
ordered cells the physical cost may exceed the booked price by the debit `D`, which is paid separately from the endpoint
reserves.  `Consumer`: `Uniform2754HighEndpointFine.poolFine` (`lateFine`, `late`), instantiating the prices on the
covered cells with the debited price.

* `EndpointPricedDebit`: the statement;
* `endpointPricedDebit_of_priced`: `EndpointPriced` gives it for every nonnegative debit (the plain statement is the case
  `D = 0`, so nothing is lost);
* `endpointPricedDebit_zero`: the two statements are equivalent for `D = 0`.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Forest.Physical
namespace Link
open Finset
open scoped Classical

noncomputable section

def EndpointPricedDebit (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop) (D : Fin 3 → ℕ → ℕ → Fin 9 → ℚ) : Prop :=
  (∀ (k : Fin 3) e, AtBy fineDest k e → weightBy fineDest k e ≠ 0 →
      ∀ j, 26 ≤ j → j < 32 → ∀ m : Fin 9,
        physCost k (e+1) j m ≤ EndTable.endPrice (weightBy fineDest k e) k.val (e+1) j m.val +
          (if proj k (e+1) j m then 0 else D k (e+1) j m)) ∧
  (∀ (k : Fin 3) e, AtBy HighSource.dest k e → weightBy HighSource.dest k e ≠ 0 →
      ∀ j, 32 ≤ j → j < 36 → ∀ m : Fin 9, (j < 33 ∨ m.val ≤ 3) →
        physCost k (e+1) j m ≤ EndTable.endPrice (weightBy HighSource.dest k e) k.val (e+1) j m.val +
          (if proj k (e+1) j m then 0 else D k (e+1) j m))

theorem endpointPricedDebit_of_priced (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop) (D : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (hD : ∀ k n j m, 0 ≤ D k n j m) (h : EndpointPriced) : EndpointPricedDebit proj D := by
  have step : ∀ (a b : ℚ) (k : Fin 3) (n j : ℕ) (m : Fin 9), a ≤ b →
      a ≤ b + (if proj k n j m then 0 else D k n j m) := by
    intro a b k n j m hab
    by_cases hp : proj k n j m
    · simp [hp, hab]
    · simp only [hp, if_false]
      linarith [hD k n j m]
  refine ⟨fun k e hA hw j h1 h2 m => step _ _ k (e+1) j m (h.1 k e hA hw j h1 h2 m),
    fun k e hA hw j h1 h2 m hm => step _ _ k (e+1) j m (h.2 k e hA hw j h1 h2 m hm)⟩

theorem endpointPricedDebit_zero (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop) :
    EndpointPricedDebit proj (fun _ _ _ _ => 0) ↔ EndpointPriced := by
  constructor
  · intro h
    refine ⟨fun k e hA hw j h1 h2 m => ?_, fun k e hA hw j h1 h2 m hm => ?_⟩
    · simpa using h.1 k e hA hw j h1 h2 m
    · simpa using h.2 k e hA hw j h1 h2 m hm
  · exact endpointPricedDebit_of_priced proj _ (fun _ _ _ _ => le_rfl)

#print axioms endpointPricedDebit_of_priced
#print axioms endpointPricedDebit_zero

end
end Link
end Forest.Physical
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

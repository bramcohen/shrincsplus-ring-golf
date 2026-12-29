import Top2752KeygenEvidence

/-!
# The keygen premises of the completeness field from the keygen tie

Status: proves the two keygen premises of the completeness field for `images2752` from a
`KeygenTie.Tie sk` for every secret key with the step fit and the cycle fit; not shown: any field
of `Tie`.

Statements.
* `keygen_total_of_tie`: for every hash function and secret key, the keygen run of
  `images2752` outputs a public key (`Keygen.Local.run`, which needs no condition on the tree's
  result: a `none` takes the plan's fallback pair).
* `keygen_off_lost`: hence the keygen premise holds for every key event `lost`.
* `key_never`: for the key event that never happens, its probability is 0, so `eK = 0` serves.
-/

namespace Alias29.U2752.KeygenTie
open ShrincsGolf OracleComp OracleComp.EvalDist
set_option autoImplicit false

theorem keygen_total_of_tie (T : ∀ sk, Tie sk)
    (hm : ∀ sk, (T sk).mL + ((T sk).mP + ((T sk).mK + (T sk).mR)) ≤
      130 * ((T sk).BL + (T sk).BP + (T sk).BR) +
        ((T sk).XL + (T sk).XP + (T sk).XR + (T sk).XK))
    (fits : ∀ sk, (budgetOf (T sk)).bound < CYCLE_LIMIT) (h : Hash) (sk : SecretKey) :
    ∃ pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk :=
  ⟨_, ((path_of_tie_at (T sk) rfl (hm sk)).run (fits sk) h).1⟩

theorem keygen_off_lost (T : ∀ sk, Tie sk)
    (hm : ∀ sk, (T sk).mL + ((T sk).mP + ((T sk).mK + (T sk).mR)) ≤
      130 * ((T sk).BL + (T sk).BP + (T sk).BR) +
        ((T sk).XL + (T sk).XP + (T sk).XR + (T sk).XK))
    (fits : ∀ sk, (budgetOf (T sk)).bound < CYCLE_LIMIT)
    (lost : SecretKey → OracleComp HashSpec Bool) :
    ∀ (h : Hash) (sk : SecretKey), evalWithAnswerFn h (lost sk) = false →
      ∃ pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk :=
  fun h sk _ => keygen_total_of_tie T hm fits h sk

theorem key_never (sk : SecretKey) :
    Pr[fun b : Bool => b = true |
      withRandomOracle ((fun _ => pure false : SecretKey → OracleComp HashSpec Bool) sk)] ≤ 0 := by
  simp [withRandomOracle, StateT.run']
  intro c h
  change (true, c) ∈ support (pure (false, ∅) : ProbComp (Bool × HashSpec.QueryCache)) at h
  simp at h

#print axioms keygen_total_of_tie
#print axioms keygen_off_lost
#print axioms key_never

end Alias29.U2752.KeygenTie

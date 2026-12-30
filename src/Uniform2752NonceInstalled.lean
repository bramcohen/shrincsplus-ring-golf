import Uniform2752NonceInputs
import Uniform2752NoncePairs

/-! Use the actual place underlying the marked subtype in both fields. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2752.Reader.PM
open Short2755.Primary.RootGame.FitsCert (P)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2000
variable {Ω R S A : Type} [Fintype Ω] [Fintype R] [Fintype S]
    {T : P → Type} {N : ℕ}

abbrev Marks (π : ∀ p, Ω × R × S → T p) (issue : P → Ω × R × S → Prop)
    (z : Ω × R × S) := {p // marked π issue p (π p z)}

theorem installedK (π : ∀ p, Ω × R × S → T p) (issue : P → Ω × R × S → Prop)
    (live : Ω → Prop) (ε : ℚ) (star mid : Ω → R → S → ℚ)
    (size : (Fintype.card {o // ¬ live o} : ℚ) = ε * Fintype.card Ω)
    (d : ∀ z, RealData (Marks π issue z) A)
    (s : ∀ z : Ω × R × S, live z.1 → ServiceData (Marks π issue z) N)
    (records : ∀ z : Ω × R × S, live z.1 → ∀ p : Marks π issue z, RecordTests p.val)
    (launch : ∀ z, LaunchInputs (d z) Subtype.val)
    (service : ∀ z h, ServiceInputs (d z) (s z h) Subtype.val (records z h))
    (stars : ∀ z h, (Fintype.card {i // (s z h).star i} : ℚ) ≤ star z.1 z.2.1 z.2.2)
    (middles : ∀ z h, (Fintype.card {i // (s z h).mid i} : ℚ) ≤ mid z.1 z.2.1 z.2.2)
    (s0 : ∀ o r a, 0 ≤ star o r a) (m0 : ∀ o r a, 0 ≤ mid o r a) :
    119808 * (∑ o, ∑ r, ∑ a, places π (marked π issue) o r a) ≤
      (∑ o, ∑ r, ∑ a, star o r a) + 119808 * (∑ o, ∑ r, ∑ a, mid o r a) +
      3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (Fintype.card R * Fintype.card S : ℚ)) :=
  hK π issue live ε star mid size d s (fun z => (launch z).real)
    (fun z h => (service z h).service) stars middles s0 m0

#print axioms installedK
#print axioms Uniform2752.Reader.PM.physicalIssue
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce

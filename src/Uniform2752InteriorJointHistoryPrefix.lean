import Uniform2752InteriorJointExitBudget
import Uniform2752InteriorParamAmount

/-! JointHistoryPrefix2752. Closed `physicalPrefix : D.Prefix b` instance via
`Histories.toPrefix` (`nonhead_at` + `forced_at` + `linked_of_last`) for `6.2.2.11`. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Histories
open Finset Labels Labels.Replay BandOrder Uniform2752InteriorBandRates
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {ι ρ Ω Λ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ} (D : M.Histories I Ω Λ)

/-- Complete physical prefix specification for a history model `D` with base `b`:
- `den : M.B = 2048`
- `rank` injective on `M.U I c`
- `headLast`: every matched head's tail is its prefix-order `latest` record
- `site`: every unmatched live site has either a `RecordLocal` or a `Seeded` local budget. -/
structure PhysicalPrefixSpec (b : ι → ℚ) where
  den : M.B = 2048
  rank : (ρ → Conf ι) → ι → ℕ
  inj : ∀ c, M.ok I c → Set.InjOn (rank c) (M.U I c)
  headLast : ∀ c, M.ok I c → ∀ z : D.Ext c, ∀ y ∈ (D.src z.val.1).heads,
    latest (M.U I c) (rank c) y (D.labs c z) (D.labs c z y) =
      some ((D.src z.val.1).tail y)
  site : ∀ c, M.ok I c → ∀ y ∈ M.U I c, (∀ t ∈ I, (c t).2 y = none) →
    ∀ f, (∃ z : D.Ext c, agrees (M.U I c) (rank c) y f (D.labs c z)) →
      Nonempty (D.Local b c (rank c) y f)

/-- Convert a `PhysicalPrefixSpec` into `D.Geometry b`. -/
def physicalGeometry (spec : D.PhysicalPrefixSpec b) : D.Geometry b where
  den := spec.den
  rank := spec.rank
  inj := spec.inj
  last := spec.headLast
  site := spec.site

/-- Closed `D.Prefix b` instance from `PhysicalPrefixSpec` (`6.2.2.11`). -/
def physicalPrefix (spec : D.PhysicalPrefixSpec b) : D.Prefix b :=
  D.toPrefix (D.physicalGeometry spec)

/-- Direct `D.Prefix b` constructor when every unmatched site is supplied with a
5-role `RoleExclusion` (`M1`) and direct `nonhead_at` `base`/`exits` tables. -/
def physicalPrefixDirect
    (den : M.B = 2048)
    (rank : (ρ → Conf ι) → ι → ℕ)
    (inj : ∀ c, M.ok I c → Set.InjOn (rank c) (M.U I c))
    (headLast : ∀ c, M.ok I c → ∀ z : D.Ext c, ∀ y ∈ (D.src z.val.1).heads,
      latest (M.U I c) (rank c) y (D.labs c z) (D.labs c z y) =
        some ((D.src z.val.1).tail y))
    (nonheadSpec : ∀ c, M.ok I c → ∀ y ∈ M.U I c, (∀ t ∈ I, (c t).2 y = none) →
      ∀ f, (∃ z : D.Ext c, agrees (M.U I c) (rank c) y f (D.labs c z)) →
      ∃ (u q s owner point d : ℕ) (A : ℚ) (base exits : Λ → ℚ),
        2 ≤ u ∧ 0 < q ∧ Fintype.card Λ = q ∧ 1024 < u * 2 ^ s ∧ owner < u ∧ point < 2049 ∧
        b y = max (value (Uniform2752InteriorBandRates.basic u q s) - d) 0 + A ∧
        (∀ l, 0 ≤ base l) ∧ (∀ l, 0 ≤ exits l) ∧
        (∀ l, base l ≤ 1 ∨ base l ≤ Fresh.rate u owner s point) ∧
        (∑ l, exits l ≤ A) ∧
        ∃ excl : RoleExclusion (M.U I c) (rank c) (D.labs c) y f d,
          (∀ l ∈ excl.E, base l = 0) ∧
          ∀ z : D.Ext c, agrees (M.U I c) (rank c) y f (D.labs c z) →
            D.base z.val.1 y ≤ (base (D.labs c z y) + exits (D.labs c z y)) / 2048) :
    D.Prefix b where
  rank := rank
  inj := inj
  last c ok z y hy :=
    let h := latest_spec (headLast c ok z y hy)
    ⟨h.2.1, h.2.2.1⟩
  nonhead c ok y hy free f ext := by
    obtain ⟨u, q, s, owner, point, d, A, base, exits, hu, hq, card, live, hw, hz,
      bill, pos, ep, cost, allow, excl, forb, hit⟩ := nonheadSpec c ok y hy free f ext
    exact D.nonhead_at free hu hq card live hw hz excl.enough den bill base exits
      pos ep cost forb allow hit

/-- Convenience mass bound combining `physicalPrefix` with `Histories.compare`. -/
theorem physicalMassBound {H : ρ → ℚ} {P : ι → ℚ}
    (fallback : Λ) (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y)
    (spec : D.PhysicalPrefixSpec b) (p : Ω → ι → ℚ)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y) :
    D.mass p ≤ M.total I b :=
  D.compare fallback h b0 (D.physicalPrefix spec) p hit

#print axioms physicalGeometry
#print axioms physicalPrefix
#print axioms physicalPrefixDirect
#print axioms physicalMassBound
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Histories

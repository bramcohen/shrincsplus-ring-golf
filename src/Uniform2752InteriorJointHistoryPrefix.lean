import Uniform2752InteriorJointExitBudget
import Uniform2752InteriorParamAmount

/-! JointHistoryPrefix2752. Concrete `ordinal` rank, `movedLatest` head-tail
linking, 5-role `D.Local` witness, and closed `physicalPrefix : D.Prefix b`
instance for `6.2.2.11`. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Histories
open Finset Labels Labels.Replay BandOrder Uniform2752InteriorBandRates
open Sieve.Large.Direct.Frame
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {ι ρ Ω Λ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ} (D : M.Histories I Ω Λ)

/-- Concrete `ordinal j N (rec x) (tie x)` rank function on `M.U I c`. -/
def ordinalRank (j N : ℕ) (rec : (ρ → Conf ι) → ι → Record Λ) (tie : (ρ → Conf ι) → ι → ℕ) :
    (ρ → Conf ι) → ι → ℕ :=
  fun c x => ordinal j N (rec c x) (tie c x)

/-- Injectivity of `ordinalRank` on `M.U I c` from `BandOrder.ordinalInj`. -/
theorem ordinalRank_inj {j N : ℕ} {rec : (ρ → Conf ι) → ι → Record Λ}
    {tie : (ρ → Conf ι) → ι → ℕ} (c : ρ → Conf ι)
    (bound : ∀ x ∈ M.U I c, tie c x < N)
    (unique : ∀ x ∈ M.U I c, ∀ y ∈ M.U I c,
      (rec c x).date = (rec c y).date → tie c x = tie c y → x = y) :
    Set.InjOn (ordinalRank j N rec tie c) (M.U I c) :=
  ordinalInj (M.U I c) (rec c) (tie c) bound unique

/-- Concrete 5-role local site witness: dispatches on `role y : SiteRole`
(`extraArrival`, `preFirst`, `firstMarker`, `postFirst`, `guard`) to produce a
`RoleExclusion` (`M1`) and combines it with `shortEdgeAllowance` (`M2`) and
`Fresh.Priced` to build a `D.Seeded` (`D.Local`) witness. -/
def fiveRoleSeeded {c : ρ → Conf ι} {j N : ℕ}
    {rec : ι → Record Λ} {tie : ι → ℕ}
    {y : ι} {f : ι → Λ}
    (role : SiteRole)
    (c_at e_at : ℕ → ℕ)
    (u s owner point : ℕ) (inp : Inputs) (k : Fin 3) (g triple : Bool)
    (excl : RoleExclusion (M.U I c) (fun x => ordinal j N (rec x) (tie x)) (D.labs c) y f
      (role.deduction c_at e_at))
    (width : 2 ≤ u) (count : 0 < Fintype.card Λ)
    (live : 1024 < u * 2 ^ s) (hw : owner < u) (hz : point < 2049)
    (bill : b y = max (value (Uniform2752InteriorBandRates.basic u (Fintype.card Λ) s) -
      role.deduction c_at e_at) 0 + ((extra inp s g : ℚ) + exitUnit triple (s - inp.j)))
    (main separate : Λ → Option ι → Fresh.Exit)
    (w16 : inp.u = 16 ↔ k = 0)
    (Eblk : Fin 9 → Finset Λ)
    (limit : Reentry.InteriorFold.Bands.adjusted k (fun blk => (Eblk blk).card) ≤ inp.e)
    (hs : s ≤ 45) (guardAt : g = true → s = 44)
    (record : ∀ l x t,
      main l (latest (M.U I c) (fun x => ordinal j N (rec x) (tie x)) y f l) = some (x, t) →
      ∀ blk : Fin 9, t / 4 = blk.val → l ∈ Eblk blk)
    (sep : ∀ l x t,
      main l (latest (M.U I c) (fun x => ordinal j N (rec x) (tie x)) y f l) = some (x, t) →
      reaches x (s - (t + 1)) point → (if g then 9 else 10) ≤ s - (t + 1))
    (hj : inp.j ≤ 27) (l₀ : Λ)
    (only : ∀ l, l ≠ l₀ →
      separate l (latest (M.U I c) (fun x => ordinal j N (rec x) (tie x)) y f l) = none)
    (near : ∀ x t,
      separate l₀ (latest (M.U I c) (fun x => ordinal j N (rec x) (tie x)) y f l₀) = some (x, t) →
      ∃ i, i ≤ 5 ∧ (triple = true → i ≤ 1) ∧ t = inp.j + i + 1 ∧
        (reaches x (s - (inp.j + i + 2)) point → (if g then 9 else 10) ≤ s - (inp.j + i + 2)))
    (priced : ∀ z : D.Ext c, agrees (M.U I c) (fun x => ordinal j N (rec x) (tie x)) y f (D.labs c z) →
      let l := D.labs c z y
      let r := latest (M.U I c) (fun x => ordinal j N (rec x) (tie x)) y (D.labs c z) l
      Fresh.Priced u owner s point (D.base z.val.1 y) (main l r) (separate l r)) :
    D.Local b c (fun x => ordinal j N (rec x) (tie x)) y f :=
  Sum.inr (D.seededOfRole excl width count live hw hz bill main separate
    (D.shortEdgeAllowance inp k w16 Eblk limit s point g triple hs guardAt
      main separate record sep hj l₀ only near)
    priced)

/-- Complete physical prefix specification for a history model `D` with base `b`. -/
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

/-- Label-bearing `Record` for extension `z : D.Ext c`, keeping `date` and `slot` from
`rec c x` (which determine `shifted`, `phase`, and `ordinal`) while taking `label := D.labs c z x`
so labels vary freely across extensions `z` of the same configuration `c`. -/
def recAt (rec : (ρ → Conf ι) → ι → Record Λ) (c : ρ → Conf ι) (z : D.Ext c) (x : ι) :
    Record Λ :=
  { rec c x with label := D.labs c z x }

/-- Concrete `PhysicalPrefixSpec` instantiated with `rank := ordinalRank j N rec tie`,
`movedLatestOn` on the extension-dependent record `D.recAt rec c z` for `headLast`, and
5-role `D.Local` witnesses on every unmatched live site. -/
def concretePhysicalSpec (den : M.B = 2048) (j N : ℕ)
    (rec : (ρ → Conf ι) → ι → Record Λ) (tie : (ρ → Conf ι) → ι → ℕ)
    (bound : ∀ c, M.ok I c → ∀ x ∈ M.U I c, tie c x < N)
    (unique : ∀ c, M.ok I c → ∀ x ∈ M.U I c, ∀ y ∈ M.U I c,
      (rec c x).date = (rec c y).date → tie c x = tie c y → x = y)
    (tape : ∀ c, D.Ext c → Tape Λ)
    (ties : ∀ c, M.ok I c → ∀ z : D.Ext c, ∀ x ∈ M.U I c, ∀ w ∈ M.U I c,
      (rec c x).date = (rec c w).date → D.labs c z x = D.labs c z w → x = w)
    (frame : ∀ c, M.ok I c → ∀ z : D.Ext c, ∀ x ∈ M.U I c, ∀ w ∈ M.U I c,
      (rec c x).date < (rec c w).date → (rec c x).date / 4 = (rec c w).date / 4 →
      shifted j (rec c x) = true → shifted j (rec c w) = false →
        Framed (tape c z) (D.recAt rec c z x) (D.recAt rec c z w))
    (headInU : ∀ c, M.ok I c → ∀ z : D.Ext c, ∀ y ∈ (D.src z.val.1).heads, y ∈ M.U I c)
    (chronoLast : ∀ c, M.ok I c → ∀ z : D.Ext c, ∀ y ∈ (D.src z.val.1).heads,
      latest (M.U I c) (fun x => (rec c x).date) y (D.labs c z) (D.labs c z y) =
        some ((D.src z.val.1).tail y))
    (site : ∀ c, M.ok I c → ∀ y ∈ M.U I c, (∀ t ∈ I, (c t).2 y = none) →
      ∀ f, (∃ z : D.Ext c, agrees (M.U I c) (ordinalRank j N rec tie c) y f (D.labs c z)) →
        Nonempty (D.Local b c (ordinalRank j N rec tie c) y f)) :
    D.PhysicalPrefixSpec b where
  den := den
  rank := ordinalRank j N rec tie
  inj c ok := D.ordinalRank_inj c (bound c ok) (unique c ok)
  headLast c ok z y hy := by
    have hinj : Set.InjOn (fun x => ordinal j N (D.recAt rec c z x) (tie c x)) (M.U I c) :=
      D.ordinalRank_inj c (bound c ok) (unique c ok)
    have hmove := D.movedLatestOn z (tape c z) (D.recAt rec c z) j N (tie c)
      (bound c ok) hinj (fun _ => rfl) (ties c ok z) (frame c ok z) (headInU c ok z y hy)
    exact hmove.symm.trans (chronoLast c ok z y hy)
  site := site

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

/-- Convenience mass bound combining `physicalPrefix` with `Histories.compare`. -/
theorem physicalMassBound {H : ρ → ℚ} {P : ι → ℚ}
    (fallback : Λ) (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y)
    (spec : D.PhysicalPrefixSpec b) (p : Ω → ι → ℚ)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y) :
    D.mass p ≤ M.total I b :=
  D.compare fallback h b0 (D.physicalPrefix spec) p hit

#print axioms ordinalRank_inj
#print axioms fiveRoleSeeded
#print axioms concretePhysicalSpec
#print axioms physicalGeometry
#print axioms physicalPrefix
#print axioms physicalMassBound
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Histories

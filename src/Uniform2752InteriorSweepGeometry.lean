import Uniform2752InteriorParamSweep

/-! # Unified `sweep` + `SeededSiteData` constructor for `Histories.Geometry` (`6.2.2.5.4.1.6`, `6.2.2.5.4.1.6.4`)

Packages `RecordLocal` and `seededSite` (`InteriorSeeded2752.md §1`, including first contact
after initial divergence when `latest = none`) under one `SweepSiteSpec`, producing
`D.Geometry b` (`sweepGeometryOfSites`) and `D.Prefix b` (`sweepPrefixOfSites`).
-/

namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Histories
open Finset Labels Labels.Replay Uniform2752InteriorBandRates
open Sieve.Large.Direct.Frame BandSites BandOrder
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (reaches)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

section SweepGeometry
variable {ι ρ Ω Λ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ} (D : M.Histories I Ω Λ)

/-- Bundled inputs to `seededSite` at an extendible free site `(c, rank, y, f)`, covering
both `latest = none` (first contact after initial divergence) and `latest = some x`. -/
structure SeededSiteData (b : ι → ℚ) (c : ρ → Conf ι) (rank : ι → ℕ)
    (y : ι) (f : ι → Λ) where
  J : Inputs
  k : Fin 3
  width : J.u = 16 ↔ k = 0
  blocks : Fin 9 → Finset Λ
  limit : Reentry.InteriorFold.Bands.adjusted k (fun i => (blocks i).card) ≤ J.e
  s : ℕ
  z : ℕ
  owner : ℕ
  d : ℕ
  g : Bool
  triple : Bool
  hs : s ≤ 45
  guard : g = true → s = 44
  main : Λ → Option ι → Fresh.Exit
  sep : Λ → Option ι → Fresh.Exit
  record : ∀ l x t, main l (latest (M.U I c) rank y f l) = some (x, t) →
    ∀ i : Fin 9, t / 4 = i.val → l ∈ blocks i
  lag : ∀ l x t, main l (latest (M.U I c) rank y f l) = some (x, t) →
    reaches x (s - (t + 1)) z → (if g then 9 else 10) ≤ s - (t + 1)
  hj : J.j ≤ 27
  l₀ : Λ
  only : ∀ l, l ≠ l₀ → sep l (latest (M.U I c) rank y f l) = none
  near : ∀ x t, sep l₀ (latest (M.U I c) rank y f l₀) = some (x, t) →
    ∃ i, i ≤ 5 ∧ (triple = true → i ≤ 1) ∧ t = J.j + i + 1 ∧
      (reaches x (s - (J.j + i + 2)) z → (if g then 9 else 10) ≤ s - (J.j + i + 2))
  hu : 2 ≤ J.u
  live : 1024 < J.u * 2 ^ s
  hw : owner < J.u
  hz : z < 2049
  E : Finset Λ
  enough : d ≤ E.card
  bill : b y = max (value (Uniform2752InteriorBandRates.basic J.u (Fintype.card Λ) s) - d) 0 +
    ((extra J s g : ℚ) + exitUnit triple (s - J.j))
  hit : ∀ a : D.Ext c, agrees (M.U I c) rank y f (D.labs c a) →
    let l := D.labs c a y
    let r := latest (M.U I c) rank y (D.labs c a) l
    l ∉ E ∧ Fresh.Priced J.u owner s z (D.base a.val.1 y) (main l r) (sep l r)

def SeededSiteData.toLocal {c : ρ → Conf ι} {rank : ι → ℕ} {y : ι} {f : ι → Λ}
    (sd : D.SeededSiteData b c rank y f) : D.Local b c rank y f :=
  D.seededSite sd.J sd.k sd.width sd.blocks sd.limit sd.s sd.z sd.owner sd.d sd.g sd.triple
    sd.hs sd.guard sd.main sd.sep sd.record sd.lag sd.hj sd.l₀ sd.only sd.near sd.hu sd.live
    sd.hw sd.hz sd.E sd.enough sd.bill sd.hit

/-- Either a `RecordLocal` witness or a `SeededSiteData` witness at an extendible free site. -/
abbrev SweepSiteSpec (b : ι → ℚ) (c : ρ → Conf ι) (rank : ι → ℕ) (y : ι) (f : ι → Λ) :=
  D.RecordLocal b c rank y f ⊕ D.SeededSiteData b c rank y f

def SweepSiteSpec.toLocal {c : ρ → Conf ι} {rank : ι → ℕ} {y : ι} {f : ι → Λ} :
    D.SweepSiteSpec b c rank y f → D.Local b c rank y f
  | .inl r => .inl r
  | .inr s => s.toLocal

/-- Construct `D.Geometry b` from `sweepRank` (`j, role, tag`), head-to-tail links, and a
per-site `SweepSiteSpec` on every extendible free site (`6.2.2.5.4.1.6`). -/
def sweepGeometryOfSites {n : ℕ} (j : Slot) (role : ι → Role) (tag : ι → Fin n)
    (inj : Function.Injective tag) (den : M.B = 2048)
    (link : ∀ c, M.ok I c → ∀ a : D.Ext c, ∀ y ∈ (D.src a.val.1).heads,
      let x := (D.src a.val.1).tail y
      let r := sweepRank j role tag
      x ∈ M.U I c ∧ r x < r y ∧ D.labs c a x = D.labs c a y ∧
        ∀ t ∈ M.U I c, r x < r t → r t < r y → D.labs c a t ≠ D.labs c a y)
    (sites : ∀ c, M.ok I c → ∀ y ∈ M.U I c, (∀ t ∈ I, (c t).2 y = none) →
      ∀ f, (∃ a : D.Ext c, agrees (M.U I c) (sweepRank j role tag) y f (D.labs c a)) →
        Nonempty (D.SweepSiteSpec b c (sweepRank j role tag) y f)) :
    D.Geometry b :=
  D.sweep j role tag inj den link fun c ok y hy free f live =>
    let ⟨sp⟩ := sites c ok y hy free f live
    ⟨sp.toLocal⟩

/-- Direct `D.Prefix b` from `sweepGeometryOfSites` via `toPrefix`. -/
def sweepPrefixOfSites {n : ℕ} (j : Slot) (role : ι → Role) (tag : ι → Fin n)
    (inj : Function.Injective tag) (den : M.B = 2048)
    (link : ∀ c, M.ok I c → ∀ a : D.Ext c, ∀ y ∈ (D.src a.val.1).heads,
      let x := (D.src a.val.1).tail y
      let r := sweepRank j role tag
      x ∈ M.U I c ∧ r x < r y ∧ D.labs c a x = D.labs c a y ∧
        ∀ t ∈ M.U I c, r x < r t → r t < r y → D.labs c a t ≠ D.labs c a y)
    (sites : ∀ c, M.ok I c → ∀ y ∈ M.U I c, (∀ t ∈ I, (c t).2 y = none) →
      ∀ f, (∃ a : D.Ext c, agrees (M.U I c) (sweepRank j role tag) y f (D.labs c a)) →
        Nonempty (D.SweepSiteSpec b c (sweepRank j role tag) y f)) :
    D.Prefix b :=
  (D.sweepGeometryOfSites j role tag inj den link sites).toPrefix

end SweepGeometry

#print axioms SeededSiteData.toLocal
#print axioms sweepGeometryOfSites
#print axioms sweepPrefixOfSites
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Histories

import ReaderInstalledSource2752
import ReaderFocusedPrepared2752

/-! # Single ordinary table for every use of a matched member
(`1.1.1.13.3.8.10.2`, `1.1.1.13.3.8.10.3`, `1.1.1.13.3.8.10.3.1–5`, `1.1.1.13.3.8.10.4–5`)

Formalizes `docs/reduction/TransportedMember2752.md`:
* `sourceWith`, `agreeWith`, `attachedWith`, `expandedWith`: parameterize `GenuineSource` by an
  explicit `tab : Member F T a D R → Tables D` (avoiding applying old eligibility to `π u.val`),
  identifying the ordinary background hash at `tab u`, attaching the menu on `extend D ∅ (tab u)`,
  and lifting attachment across `Template.expanded` via `Attached.full` (`1.1.1.13.3.8.10.3–5`).
* `transport_dep`: dependent substitution along a joint tuple equality
  `(raw, coin, tab, decoded)` before projecting any downstream component (`1.1.1.13.3.8.10.2`,
  `1.1.1.13.3.8.10.5`).
* `matched_tuple_eq`: establishes joint equality of `(u.val.2.1.1, coinAt T a D R u.val, e.2.2.1,
  decoded e)` with `(e.2.1.1, coinAt T a D R e, e.2.2.1, decoded e)` from the raw and coin
  projection equalities of `e = π u.val` (`1.1.1.13.3.8.10.2`, `1.1.1.13.3.8.10.5`).
-/

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images (request)
open _root_.Alias29.Contest (extend)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

/-! ## 1. Parameterized `GenuineSource` with explicit `tab` (`TransportedMember2752.md` §1) -/

section WithTab
variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
  {T : Tags J Z} {a : Adversary CappedWriter.size} {D : Finset Query} {R : Type}
  (rows : Member F T a D R → Row V)
  (tab : Member F T a D R → Tables D)

/-- `GenuineSource` evaluated on an explicit matched ordinary table `tab u` (`1.1.1.13.3.8.10.4`). -/
def sourceWith : GenuineSource F T a D R Empty V where
  recordAt u := (rows u).menu.ordinary (rows u).seed (extend D ∅ (tab u))
  seedAt u := (rows u).seed
  saltAt u := (rows u).salt
  tree u := (rows u).tree
  labels _ x := nomatch x.1

/-- The background hash of `sourceWith rows tab` restricted to `D` equals `tab u`
(`1.1.1.13.3.8.10.5`). -/
theorem agreeWith (u : Member F T a D R) :
    (fun q : D => ((sourceWith rows tab).recordAt u).Δ.bg q.val) = tab u := by
  funext q
  change extend D ∅ (tab u) q.val = _
  simp only [extend, dif_pos q.property]
  rfl

variable (sites : ∀ sk b, request (installationSeed sk) b ∈ D)

/-- Pre-expansion gate attachment at `extend D ∅ (tab u)` (`1.1.1.13.3.8.10.3–4`). -/
theorem attachedWith (u : Member F T a D R) (i j : Half) :
    Attached (rows u).menu (rows u).seed (extend D ∅ (tab u)) (key i j)
      (((sourceWith rows tab).template sites).gate u i j) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro q g c e y
  exact ((sourceWith rows tab).recordAt u).installed_seed D (key i j) (sites (key i j))
    u.val.2.1.1 (rows u).seed (rows u).salt q g (c := c) e y

variable [Fintype R] (n : ℕ)
  (back : LocalPool (Rows T a D R) D n → Half → Half → Tables D)

/-- Expanded-carrier gate attachment at `extend D ∅ (tab t.1)` (`1.1.1.13.3.8.10.3–5`). -/
theorem expandedWith
    (ω : {o // (((sourceWith rows tab).template sites).expanded n back).usable o})
    (i j : Half) :
    let P := (sourceWith rows tab).template sites
    let t := (P.link n).symm ω
    Attached (rows t.1).menu (rows t.1).seed (extend D ∅ (tab t.1)) (key i j)
      ((P.expanded n back).gate ω i j) := by
  let P := (sourceWith rows tab).template sites
  let t := (P.link n).symm ω
  exact (attachedWith rows tab sites t.1 i j).full
    (swapCells t.2.1 (P.decode i j t.1 t.2.2.1).2).2

end WithTab

/-! ## 2. Dependent tuple transport at a matched member (`TransportedMember2752.md` §2) -/

/-- Dependent substitution rule along a tuple equality `h : x = y`: transporting `k x` along `h`
equals `k y` (`1.1.1.13.3.8.10.2`, `1.1.1.13.3.8.10.5`). -/
theorem transport_dep {α : Type} {B : α → Type} (k : ∀ t, B t) {x y : α} (h : x = y) :
    Eq.rec (motive := fun t _ => B t) (k x) h = k y := by
  cases h
  rfl

/-- Joint tuple equality `(raw, coin, tab, decoded)` between a member `u` and its matched row
`e = π u.val` when `π` preserves the raw value and private coins (`1.1.1.13.3.8.10.2`,
`1.1.1.13.3.8.10.5`). -/
theorem matched_tuple_eq {J Z R Dec : Type} [Fintype Z] [DecidableEq J]
    {F : J → Failures} {T : Tags J Z} {a : Adversary CappedWriter.size} {D : Finset Query}
    (u : Member F T a D R) (e : Rows T a D R) (decoded : Rows T a D R → Dec)
    (hraw : u.val.2.1.1 = e.2.1.1)
    (hcoin : coinAt T a D R u.val = coinAt T a D R e) :
    (u.val.2.1.1, coinAt T a D R u.val, e.2.2.1, decoded e) =
      (e.2.1.1, coinAt T a D R e, e.2.2.1, decoded e) := by
  rw [hraw, hcoin]

#print axioms sourceWith
#print axioms agreeWith
#print axioms attachedWith
#print axioms expandedWith
#print axioms transport_dep
#print axioms matched_tuple_eq

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

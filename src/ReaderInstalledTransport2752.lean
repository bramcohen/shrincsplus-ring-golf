import ReaderInstalledSource2752
import SignLogInstalledGridScope2752
import SignLogInstalledGridTransport2752

/-! # Transported-member `MemberTab` instance and installed bridge (N5b / Risk #4)

Provides:
* `matchedMemberTab2752`: concrete `MemberTab (Member F T a D R) D` instance at
  `tab u := (matchedPerm2752 ... u.val).2.2.1` (`1.1.1.11.7`).
* `transportedTuple_eq`: equality of `(raw, coin, MemberTab.tab u, dec (π u.val))`
  with the fresh tuple at `e := π u.val` (`1.1.1.13.3.8.10.4–5`).
* `transported_agree`, `transported_attached`, `transported_expanded`, and
  `transported_background`: instantiates `ReaderInstalledSource2752` and
  `Sampling.Background` at `matchedMemberTab2752`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000
set_option exponentiation.threshold 10000

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf Finset
open _root_.Alias29.U2752 (SignerLog)
open _root_.Alias29.U2754.Images (RawTable request)
open _root_.Alias29.Contest (extend)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Uniform2752.Reader.Prep (Tags)
open Uniform2752.Reader.KernelMatch
  (rowBase oldEligible matchedPerm2752 matchedPerm2752_raw matchedPerm2752_coin matchedTab2752)
open scoped Classical
noncomputable section

section TransportedMember
variable {J Z V : Type} [Fintype Z] [DecidableEq J]
  {F : J → Failures} {T : Tags J Z}
  {a : Adversary CappedWriter.size} {D : Finset Query}
  {R : Type} [Fintype R]
  (fresh : Rows T a D R → Bool)
  (same : ∀ b l,
    Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
    Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ fresh e = l})

/-- Concrete `MemberTab` instance transporting each eligible member `u` to `(π u.val).2.2.1`. -/
def matchedMemberTab2752 : MemberTab (Member F T a D R) D where
  tab u := matchedTab2752 F T a D R fresh same u

/-- Under `matchedMemberTab2752`, the member tuple `(raw, coin, tab u, dec (π u.val))`
equals the fresh tuple at `e := π u.val`. -/
theorem transportedTuple_eq {X : Type} (dec : Rows T a D R → X) (u : Member F T a D R) :
    letI := matchedMemberTab2752 (F := F) (T := T) (a := a) (D := D) (R := R) fresh same
    let e := matchedPerm2752 F T a D R fresh same u.val
    (u.val.2.1.1, coinAt T a D R u.val, MemberTab.tab u, dec e) =
      (e.2.1.1, coinAt T a D R e, e.2.2.1, dec e) := by
  dsimp only
  refine Prod.ext (matchedPerm2752_raw F T a D R fresh same u.val).symm
    (Prod.ext (matchedPerm2752_coin F T a D R fresh same u.val).symm (Prod.ext rfl rfl))

/-- Background agreement under `matchedMemberTab2752`: `Δ.bg` restricted to `D` equals
`(π u.val).2.2.1`. -/
theorem transported_agree (rows : Member F T a D R → Row V) (u : Member F T a D R) :
    letI := matchedMemberTab2752 (F := F) (T := T) (a := a) (D := D) (R := R) fresh same
    (fun q : D => ((source rows).recordAt u).Δ.bg q.val) =
      (matchedPerm2752 F T a D R fresh same u.val).2.2.1 := by
  letI := matchedMemberTab2752 (F := F) (T := T) (a := a) (D := D) (R := R) fresh same
  exact agree rows u

/-- Installed gate attachment under `matchedMemberTab2752`. -/
theorem transported_attached (rows : Member F T a D R → Row V)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (u : Member F T a D R) (i j : Half) :
    letI := matchedMemberTab2752 (F := F) (T := T) (a := a) (D := D) (R := R) fresh same
    Attached (rows u).menu (rows u).seed
      (extend D ∅ (matchedPerm2752 F T a D R fresh same u.val).2.2.1) (key i j)
      (((source rows).template sites).gate u i j) := by
  letI := matchedMemberTab2752 (F := F) (T := T) (a := a) (D := D) (R := R) fresh same
  exact attached rows sites u i j

/-- Expanded gate attachment under `matchedMemberTab2752`. -/
theorem transported_expanded (rows : Member F T a D R → Row V)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (n : ℕ) (back : LocalPool (Rows T a D R) D n → Half → Half → Tables D)
    (ω : letI := matchedMemberTab2752 (F := F) (T := T) (a := a) (D := D) (R := R) fresh same
      {o // (((source rows).template sites).expanded n back).usable o})
    (i j : Half) :
    letI := matchedMemberTab2752 (F := F) (T := T) (a := a) (D := D) (R := R) fresh same
    let P := (source rows).template sites
    let t := (P.link n).symm ω
    Attached (rows t.1).menu (rows t.1).seed
      (extend D ∅ (matchedPerm2752 F T a D R fresh same t.1.val).2.2.1) (key i j)
      ((P.expanded n back).gate ω i j) := by
  letI := matchedMemberTab2752 (F := F) (T := T) (a := a) (D := D) (R := R) fresh same
  exact attachedExpanded rows sites n back ω i j

/-- `Sampling.Background` built from `rows` under `matchedMemberTab2752`. -/
def transported_background (rows : Member F T a D R → Row V) :
    letI := matchedMemberTab2752 (F := F) (T := T) (a := a) (D := D) (R := R) fresh same
    Background F T a D R Empty V := by
  letI := matchedMemberTab2752 (F := F) (T := T) (a := a) (D := D) (R := R) fresh same
  exact
    { recordAt := (source rows).recordAt
      agree := agree rows
      tree := (source rows).tree
      labels := (source rows).labels }

end TransportedMember

#print axioms transportedTuple_eq
#print axioms transported_agree
#print axioms transported_attached
#print axioms transported_expanded
#print axioms transported_background

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

import Uniform2754IncompleteAreaFwdL14H6X0R
import Uniform2754IncompleteAreaForwardSide
import Uniform2754IncompleteAreaNodeFee
import Uniform2754IncompleteD1AreaLanes
/-! Generated test by generators/AreaForward/side_gen.py: one area unit total from passing sweeps. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open scoped Classical
noncomputable section
variable {q t : ℕ}
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
open _root_.Uniform2754.AreaFwd.L14H6X0
namespace L14H6X0

theorem probeGood : Sw.Good tmpl where
  w17 := by decide
  S0 := by decide
  D0 := by decide
  D16 := by decide
  nr := by decide
  L0 := by decide
  lay := by decide
  top := by decide
  room := by decide
  rnd := by decide
  len := by decide
  bits := by decide
  Q0 := by decide

theorem probeTotal (v : Tilt q t (Secondary.height t Lr) Lr) (R : Roots) (r : ℕ) (x : ℚ)
    (hx : 0 ≤ x) (hh : tmpl.h = Secondary.height t Lr)
    (hI : ∀ j < 11, ∀ i < Secondary.height t Lr,
      layerFee (L:=Lr) v R r ((tmpl.p:ℚ)/1000) x i 2 / 2^(11+i-j) ≤ (tmpl.I j i : ℚ)/tmpl.Q)
    (hE : ∀ j < 11, ∀ i < Secondary.height t Lr,
      layerFee (L:=Lr) v R r ((tmpl.p:ℚ)/1000) x i 1 / 2^(11+i-j) ≤ (tmpl.E j i : ℚ)/tmpl.Q)
    (hEI : ∀ j < 11, ∀ i < Secondary.height t Lr, tmpl.E j i ≤ tmpl.I j i) :
    unitTotal tmpl.m q Lr ((tmpl.p:ℚ)/1000) (spotBonus (L:=Lr) exactFollow v R r ((tmpl.p:ℚ)/1000) x) ≤
      (Uniform2754.AreaFwd.L14H6X0.N:ℚ)/(tmpl.scale:ℚ)^2 :=
  areaSweepGenerated q Lr v R r x tmpl oL oR K K Uniform2754.AreaFwd.L14H6X0.N (by decide) (by decide) hx probeGood hh (by decide)
    hI hE hEI chkL chkR (by decide) (by decide) billOK

#print axioms probeTotal

theorem probeCapI : ∀ j < 11, ∀ i < tmpl.h, capFee (540629/500000) ((tmpl.p:ℚ)/1000) (1/1000000) tmpl.h i 2 /
    2^(11+i-j) ≤ (tmpl.I j i : ℚ)/tmpl.Q := by
  decide +kernel

theorem probeCapE : ∀ j < 11, ∀ i < tmpl.h, capFee (540629/500000) ((tmpl.p:ℚ)/1000) (1/1000000) tmpl.h i 1 /
    2^(11+i-j) ≤ (tmpl.E j i : ℚ)/tmpl.Q := by
  decide +kernel

theorem probeEI : ∀ j < 11, ∀ i < tmpl.h, tmpl.E j i ≤ tmpl.I j i := by
  decide +kernel

/-- The unit total of the lane at the terminal grid, for every root `r ≠ 1`. -/
theorem probeTerminal (v : Tilt q t (Secondary.height t Lr) Lr) (r : ℕ) (hr : r ≠ 1)
    (hbase : v.base = 540629/500000) (hh : tmpl.h = Secondary.height t Lr) :
    unitTotal tmpl.m q Lr ((tmpl.p:ℚ)/1000)
      (spotBonus (L:=Lr) exactFollow v Terminal.grid r ((tmpl.p:ℚ)/1000) (1/1000000)) ≤
      (Uniform2754.AreaFwd.L14H6X0.N:ℚ)/(tmpl.scale:ℚ)^2 := by
  have hx : (0:ℚ) ≤ 1/1000000 := by norm_num
  obtain ⟨hI,hE⟩ := capIE (P := tmpl.p) (Q := tmpl.Q) (I := tmpl.I) (E := tmpl.E) v hr hx
    (by rw [hbase,← hh]; exact probeCapI) (by rw [hbase,← hh]; exact probeCapE)
  exact probeTotal v Terminal.grid r (1/1000000) hx hh hI hE (by rw [← hh]; exact probeEI)

#print axioms probeTerminal

/-- The lane in the form `Stem.D1.laneCaps` takes. -/
theorem laneFact : Stem.D1.LaneFact q t Lr 6 5 (540629/500000) (1/1000000)
    ((Uniform2754.AreaFwd.L14H6X0.N:ℚ)/(tmpl.scale:ℚ)^2) :=
  fun v r hr hb hh => probeTerminal v r hr hb (by rw [← hh]; rfl)

#print axioms laneFact

end L14H6X0
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

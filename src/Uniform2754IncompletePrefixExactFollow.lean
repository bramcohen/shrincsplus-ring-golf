import Uniform2754IncompletePrefixFrameCount
import Uniform2754IncompletePrefixFollow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open OrbitLimits
namespace Stem

def exactFollow (y : ℤ) (u z : Spot) : ℚ :=
  let n := 11+z.1-u.1
  (residueCount n (size z.1*y+(1024+z.2) - size n*(1024+u.2)) : ℚ) / 2^n

theorem exactFollowNN (y : ℤ) (u z : Spot) : 0 ≤ exactFollow y u z := by
  unfold exactFollow
  dsimp only
  positivity

variable (d : ↥(Layout.catalog j k L q))

theorem flatExact (i : Fin q) (own : i ∈ (plain d).old) (z : Spot) :
    flat d i z ≤ exactFollow d.val.start (lastSpot d i) z := by
  unfold Source.old at own
  let m := latest (plain d).marks i
  have member : m ∈ (plain d).marks := (latestSpec _ own).1
  have key : m.key = i := (latestSpec _ own).2.1
  have early := (plain d).early m member
  have fit := Layout.fitsSample d
  rw [flat,Source.rate,if_pos own]
  by_cases hit : ∃ x, (plain d).hit k j L i z x
  · have start := hit.choose_spec.1.2 m member key
    have site : d.val.first.atSite m.i
        ((Event.path k hit.choose).site (j.val+1+m.i)) (1024+m.x) := by
      rw [←fit.first]
      exact start
    have last := combineFrames fit.reverse.symm fit.site
      (show d.val.frame.atSite z.1
        ((Event.path k hit.choose).site (j.val+1+11+z.1)) (1024+z.2) from hit.choose_spec.2.2.2)
    have steps : m.i+(11+z.1-m.i) = 11+z.1 := by omega
    rw [←steps] at last
    have count := frameCount site last
    rw [dif_pos hit]
    dsimp only [pinPrice,stopDate]
    rw [show j.val+1+11+z.1-(j.val+1+(latest (plain d).marks i).i) =
      11+z.1-m.i by unfold m; omega]
    rw [count]
    exact le_rfl
  rw [dif_neg hit]
  exact exactFollowNN ..

#print axioms flatExact
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

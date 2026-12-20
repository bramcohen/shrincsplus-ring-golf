import Uniform2754IncompletePrefixWrapCap
import Uniform2754IncompletePrefixLayoutRates
import Uniform2754IncompletePrefixUnused
import Uniform2754IncompleteReuse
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

open OrbitLimits
namespace Stem
variable (d : ↥(Layout.catalog j k L q))

def lastSpot (i : Fin q) : Spot :=
  let m := latest (plain d).marks i
  (m.i,m.x)

theorem flatFollow (i : Fin q) (own : i ∈ (plain d).old) (z : Spot) :
    flat d i z ≤ SheetMass.slotRate d.val.start (lastSpot d i) z := by
  unfold Source.old at own
  let m := latest (plain d).marks i
  have member : m ∈ (plain d).marks := (latestSpec _ own).1
  have key : m.key = i := (latestSpec _ own).2.1
  have early := (plain d).early m member
  have fit := Layout.fitsSample d
  change _ ≤ following d.val.start m.x m.i z
  rw [flat,Source.rate,if_pos own]
  by_cases hit : ∃ x, (plain d).hit k j L i z x
  · have start := hit.choose_spec.1.2 m member key
    have site : d.val.first.atSite m.i
        ((Event.path k hit.choose).site (j.val+1+m.i)) (1024+m.x) := by
      rw [←fit.first]
      exact start
    have reach := OrbitLimits.geometry (k:=k) (t:=j.val+1) fit.reverse.symm fit.site
      early site hit.choose_spec.2
    rw [dif_pos hit,following,if_pos reach]
    dsimp only [pinPrice,stopDate]
    rw [show j.val+1+11+z.1-(j.val+1+(latest (plain d).marks i).i) =
      11+z.1-m.i by unfold m; omega]
    exact wrapRate _ _ _
  rw [dif_neg hit]
  exact followNN ..

#print axioms flatFollow
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

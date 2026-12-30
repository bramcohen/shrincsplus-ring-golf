import Uniform2752NonceCache

/-! FirstAsk with the schema's actual history and labels. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.ReaderService
open Uniform2752.Reader.PM
open Channel _root_.Alias29.TableRun Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary Windows RateAudit Counter92 Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
namespace Physical
open Uniform2754.Calls.Wire (Ring Position widen)
variable {sz : Sizes} {K V : Type} {n : ℕ} (G : ReaderGateP sz K V)
    (x : K × Coord → Label) (t : Raw sz Bool) (d : Tp n)

abbrev Locator := Position → Fin 256 → Loc × Loc

def siteZeros (L : Locator) (p : P) : Zeros p := fun i =>
  let pair := L (widen (packed p)) (siteIndex p i)
  (G.Q.Z pair.1,G.Q.Z pair.2)

def releasedAt (p : P) (z : Zeros p) (i : ℕ) : Prop :=
  ∃ j, G.zavail (Run ((schema G.Δ).service d) t x i).1.2
    (G.Q.zeros (packets p z j)).1 = true

theorem schemaFirst (shape : G.Q.isQ = isQuarter) (apart : FamDisj G.fams)
    (L : Locator) (layout : ∀ r : Ring, isQuarter r → G.Q.zeros r = L r.p r.site)
    {p : P} {i : ℕ}
    (read : deletedAt ((schema G.Δ).service d) t x p (siteZeros G L p) i)
    (prior : ∀ u < i, ¬ deletedAt ((schema G.Δ).service d) t x p (siteZeros G L p) u) :
    FirstAsk p (releasedAt G x t d p (siteZeros G L p) i)
      (InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d) i) := by
  obtain ⟨j,es,k,rel,run⟩ := read
  have fresh := tupleUncached _ _ _ prior j
  rw [run] at fresh
  refine FirstAsk.seen G shape apart G.Δ x t d i (siteZeros G L p) j k es rel
    run fresh ?_ ?_ id
  · intro unreleased
    cases e : G.zavail es (G.Q.zeros (packets p (siteZeros G L p) j)).1 with
    | false => rfl
    | true =>
      apply False.elim
      apply unreleased
      refine ⟨j,?_⟩
      rw [run]
      exact e
  · rw [layout _ (valid_packet p (siteZeros G L p) j)]
    rfl

#print axioms schemaFirst
end Physical
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed

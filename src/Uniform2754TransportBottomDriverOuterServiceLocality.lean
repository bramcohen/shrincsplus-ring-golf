import Uniform2754TransportBottomDriverOuterServiceKeep
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

variable (V : Table) (keep : kept c ss U V n)
include keep
omit keep in
theorem same_original {X Y K : Type} (w : Layout K) (a : K → Accepted)
    (u : Setup K X) (v : Setup K Y) :
    original (w.build a u) = original (w.build a v) := rfl
theorem local_fixed (p : Place) :
    entry c (ss p) p U d = entry c (ss p) p (patch U V p) d ∧
    ∀ q k, one q = some k →
      (openCell (core c (ss p) p) U q k ↔ openCell (core c (ss p) p) (patch U V p) q k) := by
  by_cases e : ∃ y, (core c (ss p) p).actual U (ss p).fuel y
  · obtain ⟨y,h⟩ := e
    obtain ⟨g,l,r⟩ := kept_data U (patch U V p) (core c (ss p) p) y h (patch_safe c ss U V keep p y h) d
    exact ⟨(recorded c (ss p) p U d y h).trans ((congrArg some l).trans
      (recorded c (ss p) p (patch U V p) d y g).symm),r⟩
  rw [patch_idle c ss U V keep p e]
  exact ⟨rfl,fun _ _ _ => Iff.rfl⟩

theorem local_equiv (p : Place) :
    entry c (ss p) p U d = entry c (ss p) p V d ∧
    ∀ q k, one q = some k →
      (openCell (core c (ss p) p) U q k ↔ openCell (core c (ss p) p) V q k) := by
  obtain ⟨l,r⟩ := local_fixed c ss U d V keep p
  have eq : agreesAt p (patch U V p) V := by
    intro k h
    rw [patch,if_pos (owner_eq h)]
  have ext (k) (hk : ¬LocalKey k) : patch U V p k = V k :=
    (agreed c ss U V keep p k hk).trans (unchanged c ss U V keep k hk).symm
  have e := fun y => (patch_actual c ss U V keep p y).symm
  refine ⟨l.trans (entry_same c (ss p) d eq ext e),?_⟩
  intro q k h
  rw [r q k h]
  let z := core c (ss p) p
  by_cases a : ∃ y, z.actual V z.fuel y
  · obtain ⟨y,g⟩ := a
    have f := (e y).mpr g
    have me : z.menus (patch U V p) y f = z.menus V y g := menus_same eq ext f g
    refine slot_kept (patch U V p) V z y f g ?_ ?_ q k h
    · rw [me]
      exact reflexive _
    rw [me]
    exact same_original _ _ _ _
  exact iff_of_false (fun ⟨y,f,_⟩ => a ⟨y,(e y).mp f⟩) (fun ⟨y,g,_⟩ => a ⟨y,g⟩)
#print axioms local_equiv
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

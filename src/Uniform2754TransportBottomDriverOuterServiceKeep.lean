import Uniform2754TransportBottomDriverOuterServiceSafe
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
variable {sz : Sizes} {n : ℕ} (T U : Table) (z : Config) (y : z.Outcome) (h : z.actual T z.fuel y)
    (g : z.actual U z.fuel y)
theorem eligible_iff (ok : Cell → Prop) (q : Query) (k : Cell) :
    eligible ok q = some k ↔ one q = some k ∧ ok k := by
  unfold eligible
  cases h : one q with
  | none => simp
  | some l =>
    by_cases e : l = k
    · subst l; simp [Option.filter]
    simp [Option.filter,e]
theorem open_iff (q : Query) (k : Cell) (e : one q = some k) :
    openCell z T q k ↔ selectedRegion z.layout q ∧
      eligible (vacant z.layout (z.menus T y h) (z.study T y h)) q = some k := by
  rw [eligible_iff]
  constructor
  · rintro ⟨w,hw,u,v⟩
    have he := Option.some.inj (h.1.symm.trans hw.1)
    subst w
    exact ⟨u,e,v⟩
  exact fun a => ⟨y,h,a.1,a.2.2⟩
theorem slot_kept
    (m : MatchSlots (z.menus T y h) (z.menus U y g))
    (sel : original (z.layout.build (z.menus U y g) (z.study U y g)) =
      original (z.layout.build (z.menus T y h) (z.study T y h))) :
    ∀ q k, one q = some k → (openCell z T q k ↔ openCell z U q k) := by
  intro q k e
  rw [open_iff T z y h q k e,open_iff U z y g q k e]
  exact and_congr_right (fun hr => by rw [test_same z.layout _ _ _ _ m sel q hr])

theorem kept_data (safe : AgreesOff z.layout T U (z.menus T y h) (z.study T y h))
    (d : Tape n) :
    ∃ g : z.actual U z.fuel y,
      localPart z d T y h = localPart z d U y g ∧
      ∀ q k, one q = some k → (openCell z T q k ↔ openCell z U q k) := by
  let w := z.layout
  let a := z.menus T y h
  let u := z.study T y h
  let x := original (w.build a u)
  have re := replay_data z.m z.pos z.key z.policy z.fuel z.again z.fs T y h x (admitted _) U
  have hu := @untouched
  simp only [mem_inter,surroundings_mem,historyPart,part,mem_filter,mem_univ,true_and] at re hu
  obtain ⟨g,known,m,sel⟩ := re (hu w (Bottom.base z.key T) T U (control z.m z.pos (evidence z.policy T))
    (Success.run z.m z.pos z.key z.policy T z.fuel y h) z.again z.fs safe)
  let c := z.menus U y g
  let v := z.study U y g
  have eq : (w.build a u).excluded = (w.build c v).excluded := QueueSite.fixed a (a':=c) m.loss
  have st : z.cfg U y g = z.cfg T y h := by
    unfold Config.cfg
    rw [known,eq]
  refine ⟨g,?_,slot_kept T U z y h g m sel⟩
  unfold localPart
  rw [st]
  exact portion_safe a c u v T U _ d m sel safe
#print axioms kept_data
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

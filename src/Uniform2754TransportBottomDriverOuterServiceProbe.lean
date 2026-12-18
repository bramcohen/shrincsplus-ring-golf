import Uniform2754TransportBottomDriverOuterServiceAction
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
variable {U T : Table} {n : ℕ} (d : Tape n) (c : Config)
    (eq : agreesAt c.pos U T) (ext : ∀ k, ¬LocalKey k → U k = T k)
    (same : ∀ y, c.actual U c.fuel y ↔ c.actual T c.fuel y)
include eq ext same
theorem moves (i : Fin n) (a : ℕ) (h : Adaptive.probe d c U i a) : Adaptive.probe d c T i a := by
  obtain ⟨y,hu,h⟩ := h
  have ht := (same y).mp hu
  refine ⟨y,ht,?_⟩
  have me : c.menus U y hu = c.menus T y ht := menus_same eq ext hu ht
  have he := tested_equal d c eq ext y hu ht i
  let cost (v : Owner c.m → Accepted) (act : Action (Owner c.m × Coord)) :=
    let x := fun j => let s := QueueSite.marks v j; s.a.val s.d s.a.selected
    Action.live c.layout (fun j => (QueueSite.marks v j).excluded) act x ∧ (act.view x).2 = a
  exact (congrArg₂ cost me he).mp h
theorem probe_eq (i : Fin n) (a : ℕ) :
    Adaptive.probe d c U i a ↔ Adaptive.probe d c T i a :=
  ⟨moves d c eq ext same i a,
    moves d c (fun k h => (eq k h).symm) (fun k h => (ext k h).symm) (fun y => (same y).symm) i a⟩
#print axioms probe_eq
theorem active_eq :
    (U ∈ c.good ∧ 1 ≤ c.guesses d U) ↔ (T ∈ c.good ∧ 1 ≤ c.guesses d T) := by
  have a : U ∈ c.good ↔ T ∈ c.good := by
    simp only [Config.good,successes,mem_filter,mem_univ,true_and]
    exact exists_congr same
  rw [←a]
  apply and_congr_right
  intro hs
  simp only [Config.good,successes,mem_filter,mem_univ,true_and] at hs
  obtain ⟨y,h⟩ := hs
  rw [guess_equal d c eq ext y h ((same y).mp h)]
theorem request_eq (i : Fin n) :
    (U ∈ c.good ∧ ∃ a, Adaptive.probe d c U i a) ↔ (T ∈ c.good ∧ ∃ a, Adaptive.probe d c T i a) := by
  apply and_congr
  · simp only [Config.good,successes,mem_filter,mem_univ,true_and]
    exact exists_congr same
  exact exists_congr (probe_eq d c eq ext same i)
#print axioms active_eq
#print axioms request_eq
end Services
namespace Services
variable {sz : Sizes} {n : ℕ} (R : Table) (c : Common sz) (ss : Place → Spec sz)
    (d : Tape n) (b : Table) (r : Place → Table)
    (hr : ∀ p l, ¬LocalKey l → r p l = R l)
include hr
theorem family_eq (p : Place) :
    Adaptive.frozen (family c ss d) b p (fun _ => readAll r) =
      Adaptive.frozen (family c ss d) b p r := by
  rw [freeze,freeze]
  have e : assemble c ss d (fun _ => readAll r) = assemble c ss d r := by
    funext i
    exact entry_same c (ss i) d (read_local r i)
      (fun l hl => (hr (owner l) l hl).trans (hr i l hl).symm)
      (fun y => actual_iff R r hr _ i _ _ _ y)
  exact congrArg (mounted c (ss p) p) e
theorem transport (P : Config → Table → Prop)
    (law : ∀ (z : Config) U T, agreesAt z.pos U T → (∀ k, ¬LocalKey k → U k = T k) →
      (∀ y, z.actual U z.fuel y ↔ z.actual T z.fuel y) →
      ((U ∈ z.good ∧ P z U) ↔ (T ∈ z.good ∧ P z T))) (p : Place) :
    let y := Adaptive.frozen (family c ss d) b p
    (readAll r ∈ bits c ss p ∧ P (y (fun _ => readAll r)) (readAll r)) ↔
      (r p ∈ bits c ss p ∧ P (y r) (r p)) := by
  dsimp only
  rw [family_eq R c ss d b r hr p]
  exact law (Adaptive.frozen (family c ss d) b p r) (readAll r) (r p) (read_local r p) (fun l hl => (hr (owner l) l hl).trans (hr p l hl).symm)
      (fun y => actual_iff R r hr _ p _ _ _ y)
#print axioms transport
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

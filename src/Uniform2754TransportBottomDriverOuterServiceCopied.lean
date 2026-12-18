import Uniform2754TransportBottomDriverOuterServiceOpen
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

variable (V : Table)
structure Coupled : Prop where
  fixed : ∀ k, (∀ i, (assignment c ss U n).key d i ≠ some k) → V k = U k
  copied : ∀ i k, (assignment c ss U n).key d i = some k → V k = d i
theorem Coupled.preserved (g : Coupled c ss U d V) : kept c ss U V n :=
  fun k h => g.fixed k (h d)
theorem copied_row (coupled : Coupled c ss U d V) (p : Place)
    (y : (row c ss U d p).Outcome) (h : (row c ss U d p).actual U (ss p).fuel y) :
    let z := row c ss U d p
    let a := z.menus U y h
    let u := z.study U y h
    let b := z.cfg U y h
    Installed z.layout a u (physicalDraw z.layout a u U) b.1
      (compile z.pg z.adv z.tp b.2) d V := by
  intro z a u b i k key
  let w := z.layout
  let dr := physicalDraw w a u U
  let pg := compile z.pg z.adv z.tp b.2
  let s := walk w a u dr b.1 pg (gate w) d i.val
  change atStep w a u (gate w) (vacant w a u) s = some k at key
  unfold atStep at key
  cases e : observation w a u (gate w) s with
  | none => rw [e] at key; contradiction
  | some q =>
    rw [e,sb] at key
    obtain ⟨one,vac⟩ := (eligible_iff _ _ _).mp key
    obtain ⟨ask,used⟩ := observed _ _ _ _ q e

    have meet : Run.Meets (Adaptive.machineView d z U y h) (answers c ss d U) n :=
      serves c (ss p) p U d (panel c ss U d) rfl y h
    have hp : (answers c ss d U).peek i.val = some q := (Run.peek_eq meet i).symm.trans ask
    apply coupled.copied i k
    change ((answers c ss d U).peek i.val).bind (slot c ss U) = some k
    rw [hp,sb,slot_iff]
    exact ⟨one,p,y,h,used,vac⟩
#print axioms copied_row
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

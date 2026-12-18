import Uniform2754TransportBottomDriverOuterServiceLocality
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
theorem samePlan {C Y : Type} (l r : Exchange.Schedule C Y n)
    (same : ∀ t i, l.key t i = r.key t i) : l = r := by
  have eq := funext fun t => funext (same t)
  cases l; cases r
  simp only at eq
  cases eq
  rfl
theorem opt_ext {A : Type} (a b : Option A) (h : ∀ x, a = some x ↔ b = some x) : a = b := by
  cases a with
  | some y => exact ((h y).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some y => exact (h y).mpr rfl
include keep in
theorem assignment_same : assignment c ss U n = assignment c ss V n := by
  apply samePlan
  intro t i
  have eq : slot c ss U = slot c ss V := by
    funext q
    apply opt_ext
    intro k
    rw [slot_iff,slot_iff]
    exact and_congr_right fun hk => exists_congr fun p => (local_equiv c ss U t V keep p).2 q k hk
  have e : panel c ss U t = panel c ss V t :=
    funext fun p => (local_equiv c ss U t V keep p).1
  change (((response c ss U t).driver c.tree).peek i.val).bind (slot c ss U) =
    (((response c ss V t).driver c.tree).peek i.val).bind (slot c ss V)
  rw [response,response,eq,e]

theorem opened (R : Table) (k : Mask) (n : ℕ) :
    Exchange.OpenOn (accepted R c ss k) (fun T => assignment c ss T n) := by
  intro T h V keep
  refine ⟨?_,(assignment_same c ss T V keep).symm⟩
  simp only [accepted,sliceGood,mem_filter,surroundings_mem] at h ⊢
  exact ⟨fun l hl => (unchanged c ss T V keep l hl).trans (h.1 l hl),
    (patch_mask c ss T V keep).trans h.2⟩
#print axioms opened
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

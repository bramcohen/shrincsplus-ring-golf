import Uniform2754TransportBottomDriverOuterPositionUnique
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
variable {P : Type} [Fintype P] [DecidableEq P] {Q : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Charge Q) (blank : Table)
def selected (fallback : (P → Table) → Fin (Q-2) → Action.Pair)
    (r : P → Table) (i : Fin (Q-2)) : Action.Pair :=
  if ∃ p, owes ok z blank r p i then Action.middlePair else fallback r i
def scheduled (r : P → Table) (i : Fin (Q-2)) : ℚ :=
  if ∃ p, owes ok z blank r p i then Probe.ceiling else 0
variable (fallback : (P → Table) → Fin (Q-2) → Action.Pair)
def foreignRent (r : P → Table) (i : Fin (Q-2)) : ℚ :=
  if ∃ p, owes ok z blank r p i then 0 else (fallback r i).input
theorem splitPrice (r : P → Table) (i : Fin (Q-2)) :
    scheduled ok z blank r i + foreignRent ok z blank fallback r i =
      (selected ok z blank fallback r i).input := by
  unfold scheduled foreignRent selected
  split <;> simp [Action.middlePair]
theorem splitCaps (r : P → Table) (i : Fin (Q-2)) :
    scheduled ok z blank r i + foreignRent ok z blank fallback r i ≤ Menu.f ∧
    scheduled ok z blank r i + foreignRent ok z blank fallback r i +
      (selected ok z blank fallback r i).output ≤ Menu.c := by
  rw [splitPrice]
  exact ⟨Action.Pair.cap _,Action.Pair.joint _⟩
theorem paid (k : P → Prop) (aligned : Aligned ok z)
    (event : (P → Table) → ℚ)
    (cover : ∀ r, vector ok r = k → event r ≤ ∑ p, localCost ok z blank p r)
    (distinct : ∀ r, Function.Injective (fun p => (fixed z blank p r).pos))
    (agree : ∀ r, vector ok r = k → Coherent ok z blank r) :
    (counting (P → Table)).ev (only ok k event) ≤
      (counting (P → Table)).ev (only ok k fun r => ∑ i, scheduled ok z blank r i) := by
  apply position_bound ok z blank k aligned event _ cover distinct agree
  · intro r i
    unfold scheduled
    split
    · exact Action.middlePair.ni
    exact le_rfl
  intro r p i hi
  rw [scheduled,if_pos (show ∃ p, owes ok z blank r p i from ⟨p,hi⟩)]
#print axioms paid
#print axioms splitCaps
end Joint
end Outer
end
end Uniform2754.Compiler.Tape

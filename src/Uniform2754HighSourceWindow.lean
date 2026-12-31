import Uniform2754HighSourceTop
import Alias29ContactsDrawAll
import Alias29ContactsPairTier
import Alias29ContactsEvents
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Alias29ContactsTrace
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset Contacts Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000
namespace Window
variable (k : Fin 3) {width : ℕ} {R : Type} [Fintype R]
def patch (a : ℕ) (x : Core k) (b : Bits width) : Core k :=
 (x.1,fun i => if h : a ≤ i.val ∧ i.val < a+width then b ⟨i.val-a,by omega⟩ else x.2 i)
def rewriteBits (a : ℕ) (x : Ticket) (b : Bits width) :=
 (draw k).symm (patch k a (draw k x).1 b,(draw k x).2)
end Window
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

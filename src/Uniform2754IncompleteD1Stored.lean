import Uniform2754IncompletePrefixScalarColumns

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

def packed {q : ℕ} (a : Ledger q) (d : ℕ) : ℚ≥0 :=
  ⟨a.moment d,a.momentNN d⟩

private theorem storedOf {q : ℕ} (j : Fin 44) (k : Fin 3) (hn : 0 < q) (a : Ledger q)
    (same : ∀ d, a.moment d =
      avg (fun x : Ticket => Stopped.moment (Stopped.family k x hn j.isLt) d)) :
    Layout.Stored j k hn (packed a) := by
  intro d _
  rw [←same d]
  exact le_rfl

/-- Exact moments of the stopped history distribution. -/
def moments (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  packed (Layout.allRows j k (Nat.succ_pos i.val))

theorem stored (j : Fin 44) (k : Fin 3) (i : Fin 28) :
    Layout.Stored j k (Nat.succ_pos i.val) (moments j k i) :=
  storedOf j k (Nat.succ_pos i.val) (Layout.allRows j k (Nat.succ_pos i.val))
    (Layout.allMoment j k (Nat.succ_pos i.val))

#print axioms stored
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
